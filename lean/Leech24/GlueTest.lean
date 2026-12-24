import Leech24.GlueCount

/-!
# Enumeration by exterior squared length and the two glue bits
-/
namespace Leech24.SwitchTest

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

theorem row0 : sumY (charge false 0 0 0) = row 0 := by decide +kernel

theorem row1 : sumY (charge false 1 0 1) = row 1 := by decide +kernel

theorem row2 : sumY (charge false 1 1 0) = row 1 := by decide +kernel

theorem row3 : sumY (charge false 1 1 1) = row 1 := by decide +kernel

theorem row4 : sumY (charge false 2 0 1) = row 2 := by decide +kernel

theorem row5 : sumY (charge false 2 1 0) = row 2 := by decide +kernel

theorem row6 : sumY (charge false 2 1 1) = row 2 := by decide +kernel

theorem row7 : sumY (charge false 3 0 0) = row 3 := by decide +kernel

theorem row8 : sumY (charge false 4 0 0) = row 4 := by decide +kernel

theorem row9 : sumY (charge true 0 0 0) = row 0 := by decide +kernel

theorem row10 : sumY (charge true 1 1 0) = row 1 := by decide +kernel

theorem row11 : sumY (charge true 1 1 1) = row 1 := by decide +kernel

theorem row12 : sumY (charge true 2 0 1) = row 2 := by decide +kernel

theorem row13 : sumY (charge true 4 0 0) = row 4 := by decide +kernel

def Known (e : Bool) (r a b : Int) :=
  (e = false ∧ r = 0 ∧ a = 0 ∧ b = 0) ∨
  (e = false ∧ r = 1 ∧ a = 0 ∧ b = 1) ∨
  (e = false ∧ r = 1 ∧ a = 1 ∧ b = 0) ∨
  (e = false ∧ r = 1 ∧ a = 1 ∧ b = 1) ∨
  (e = false ∧ r = 2 ∧ a = 0 ∧ b = 1) ∨
  (e = false ∧ r = 2 ∧ a = 1 ∧ b = 0) ∨
  (e = false ∧ r = 2 ∧ a = 1 ∧ b = 1) ∨
  (e = false ∧ r = 3 ∧ a = 0 ∧ b = 0) ∨
  (e = false ∧ r = 4 ∧ a = 0 ∧ b = 0) ∨
  (e = true ∧ r = 0 ∧ a = 0 ∧ b = 0) ∨
  (e = true ∧ r = 1 ∧ a = 1 ∧ b = 0) ∨
  (e = true ∧ r = 1 ∧ a = 1 ∧ b = 1) ∨
  (e = true ∧ r = 2 ∧ a = 0 ∧ b = 1) ∨
  (e = true ∧ r = 4 ∧ a = 0 ∧ b = 0)

instance (e : Bool) (r a b : Int) : Decidable (Known e r a b) := by unfold Known; infer_instance

theorem reached : ∀ (e : Bool) (x y z : Key), baseTest e (x,y,z) →
    Known e (zs (x,y,z)) (aTag (x,y,z)) (bTag (x,y,z)) := by decide +kernel

theorem known : ∀ (e : Bool) (v : OuterKey), baseTest e v →
    Known e (zs v) (aTag v) (bTag v) := fun e v => reached e v.1 v.2.1 v.2.2

theorem checked {e : Bool} {r a b : Int} (h : Known e r a b) :
    sumY (charge e r a b) = row r := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13

theorem totals : ∀ e, total e = wanted e := by decide +kernel

end Leech24.SwitchTest
