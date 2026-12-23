import Lean.Replay

/-!
# Replay project declarations against a fresh environment

This optional second pass accepts the installed standard library and mathlib.
Only external dependencies are imported into the kernel environment used for
rechecking. No Leech24 module is allowed in that initial environment.
-/
open Lean

def projectModule (n : Name) : Bool := (`Leech24).isPrefixOf n

structure Project where
  seen : NameSet := {}
  deps : NameSet := {}
  modules : Array (Name × ModuleData) := #[]

/-- Read project files in dependency order without importing their declarations. -/
partial def collectFiles (name : Name) (p : Project) : IO Project := do
  if p.seen.contains name then return p
  let (md, _) ← readModuleData (← findOLean name)
  let mut p := { p with seen := p.seen.insert name }
  for dep in md.imports do
    if projectModule dep.module then
      p ← collectFiles dep.module p
    else
      p := { p with deps := p.deps.insert dep.module }
  return { p with modules := p.modules.push (name,md) }

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := (args.headD "Leech24").toName
  unless projectModule root do throw <| IO.userError "Expected a Leech24 module."
  let files ← collectFiles root {}
  let imports : Array Import := files.deps.toList.toArray.map fun n => {module := n}
  let mut fresh ← importModules imports {} (trustLevel := 0)
  if fresh.header.moduleNames.any projectModule then
    throw <| IO.userError "Unexpected project import in the starting environment."
  let mut modules := 0
  let mut declarations := 0
  let mut theorems := 0
  let mut repeated := 0
  let mut generated := 0
  let mut uniqueTheorems := 0
  IO.println s!"Replaying {root} with {fresh.header.moduleNames.size} external modules."
  let start ← IO.monoMsNow
  (← IO.getStdout).flush
  for (name,md) in files.modules do
      modules := modules + 1
      -- Reset the elaborator's per-file table of normalized private names.
      -- Keep exactly the same kernel environment between adjacent modules.
      fresh := Environment.ofKernelEnv fresh.toKernelEnv
      let mut table : Std.HashMap Name ConstantInfo := {}
      for ci in md.constants do
        -- The compiler may emit an unsafe execution helper for a recursive
        -- definition. Keep it out of the proof environment. The kernel must
        -- validate the safe definition and each theorem without that helper.
        if (ci.isUnsafe || ci.isPartial) && ci.name.toString.endsWith "._unsafe_rec" then
          if let .defnInfo _ := ci then
            generated := generated + 1
            continue
        if ci.isUnsafe || ci.isPartial then
          throw <| IO.userError s!"Cannot replay unsafe or partial {ci.name} in {name}."
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Unexpected project axiom {ci.name}."
        if let .thmInfo _ := ci then theorems := theorems + 1
        if table.contains ci.name then throw <| IO.userError s!"Local duplicate {ci.name}."
        if let some old := fresh.toKernelEnv.find? ci.name then
          -- Lean generates the same equation theorem in separate import branches.
          -- Require the same proposition and check every proof with a fresh name.
          match old, ci with
          | .thmInfo prev, .thmInfo ti =>
            unless prev.type == ti.type && prev.levelParams == ti.levelParams do
              throw <| IO.userError s!"Conflicting theorem {ci.name} in {name}."
            repeated := repeated + 1
            let alt := Name.num `Leech24ReplayCopy repeated
            if table.contains alt || (fresh.toKernelEnv.find? alt).isSome then
              throw <| IO.userError s!"Unexpected copy name {alt}."
            table := table.insert alt (.thmInfo {ti with name := alt, all := [alt]})
          | _, _ => throw <| IO.userError s!"Repeated non-theorem {ci.name} in {name}."
        else
          if let .thmInfo _ := ci then uniqueTheorems := uniqueTheorems + 1
          table := table.insert ci.name ci
      try
        fresh ← Environment.replay table fresh
      catch e =>
        throw <| IO.userError s!"Kernel replay failed in {name}. {e}"
      for (n, ci) in table.toList do
        let some c := fresh.toKernelEnv.find? n | throw <| IO.userError s!"Missing {n} in {name}."
        unless c.type == ci.type do throw <| IO.userError s!"Type mismatch for {n}."
      declarations := declarations + table.size
      if modules % 20 == 0 then
        IO.println s!"{modules} modules, {declarations} declarations, {theorems} theorems, last {name}."
        (← IO.getStdout).flush
  if modules == 0 || theorems == 0 then throw <| IO.userError "No theorems to check."
  let stop ← IO.monoMsNow
  IO.println s!"Kernel replay passed. Modules {modules}, declarations {declarations}, theorem declarations {theorems}."
  IO.println s!"Generated recursion helpers excluded from the replay environment {generated}."
  IO.println s!"Distinct new theorem names {uniqueTheorems}. Repeated proofs rechecked under fresh names {repeated}."
  IO.println s!"Elapsed {stop - start} ms for kernel replay."
