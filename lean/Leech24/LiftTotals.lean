import Leech24.LiftChecksThird
import Leech24.LiftChecks0
import Leech24.LiftChecks8
import Leech24.LiftChecks10
import Leech24.LiftChecks12
import Leech24.LiftChecks14
import Leech24.LiftChecks16
import Leech24.LiftChecks18
import Leech24.LiftChecks20
import Leech24.LiftChecks22
import Leech24.LiftChecks24

/-!
# Combining all possible weights in Table B4
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem count_by_weight (g : Nat → Nat) :
    count7 g = 3 * (test7 0 g + test7 8 g + test7 10 g + test7 12 g + test7 14 g + test7 16 g + test7 18 g + test7 20 g + test7 22 g + test7 24 g) := by
  simp [count7,weights,upto,accumulate,Nat.add_assoc]

theorem seventh :
    count7 allInputs = 292917 ∧ count7 isShort = 28854 ∧ count7 isMissing = 8814 := by
  refine ⟨?_,?_,?_⟩
  · rw [count_by_weight,inputs0,inputs8,inputs10,inputs12,inputs14,inputs16,inputs18,inputs20,inputs22,inputs24]
  · rw [count_by_weight,short0,short8,short10,short12,short14,short16,short18,short20,short22,short24]
  rw [count_by_weight,missed0,missed8,missed10,missed12,missed14,missed16,missed18,missed20,missed22,missed24]

/-- Inputs, excluded, compared, strictly underestimated. The absence of
overestimates follows from set inclusion for every choice of residues. -/
def totals (count : (Nat → Nat) → Nat) :=
  (count allInputs, count isShort, count allInputs-count isShort, count isMissing)

theorem table_B4 : totals count3 = (2280,244,2036,3) ∧
    totals count7 = (292917,28854,264063,8814) := by
  unfold totals
  rw [third.1,third.2.1,third.2.2,seventh.1,seventh.2.1,seventh.2.2]
  decide

end Leech24.Comparison
