import Leech24
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Audit the transitive dependencies of all declarations in the project

The traversal uses the same kernel-environment routine as `#print axioms`.
A common visited set keeps the audit linear in the reachable declarations.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut st : Lean.CollectAxioms.State := {}
  let mut modules := 0
  let mut theorems := 0
  let mut declarations := 0
  for idx in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[idx]!
    if (`Leech24).isPrefixOf m then
      modules := modules + 1
      for ci in env.header.moduleData[idx]!.constants do
        declarations := declarations + 1
        if let .thmInfo _ := ci then
          theorems := theorems + 1
        let (_, next) := ((CollectAxioms.collect ci.name).run env).run st
        st := next
  if modules < 2 || theorems = 0 then throwError "No proof modules imported"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in st.axioms do
    if !allowed.contains ax then throwError "Unapproved dependency {ax}"
  logInfo m!"Leech24 audit passed. Modules {modules}, declarations {declarations}, theorem declarations {theorems}."
  logInfo m!"All transitive axioms {st.axioms}"

#check Leech24.Packing.theorem_A
#print axioms Leech24.Packing.theorem_A
#check Leech24.Stability.theorem_B
#print axioms Leech24.Stability.theorem_B
#check Leech24.Stability.near_gap
#check Leech24.Stability.near_recovery
#print axioms Leech24.Stability.near_recovery

#check Leech24.SpectrumGrid.rigidity
#print axioms Leech24.SpectrumGrid.rigidity
#check Leech24.SpectrumGrid.equation_F1
#print axioms Leech24.SpectrumGrid.equation_F1
#check Leech24.Stability.near_gram
#check Leech24.Stability.optimal_order
#print axioms Leech24.Stability.optimal_order
#check Leech24.Intrusion.eq_D5
#check Leech24.Intrusion.mark_test
#check Leech24.Intrusion.isolate
#check Leech24.Intrusion.density_intrusion
#print axioms Leech24.Intrusion.density_intrusion
#check Leech24.Intrusion.no_tail

#check Leech24.Ternary.equation_B7
#check Leech24.Ternary.agreement
#print axioms Leech24.Ternary.agreement
#check Leech24.Ternary.example3
#check Leech24.Ternary.example7
#check Leech24.Mixed.mixed_moment
#print axioms Leech24.Mixed.mixed_moment
#check Leech24.Mixed.witness
#check Leech24.SignedWeights.table_C2
#print axioms Leech24.SignedWeights.table_C2
#check Leech24.Counting.table_D2
#print axioms Leech24.Counting.table_D2
#check Leech24.Counting.table_F3
#check Leech24.Counting.totals_F8
