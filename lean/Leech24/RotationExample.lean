import Leech24.TernaryDigit

/-!
# The changed and unchanged parity signs in the example in B.9.3
-/
namespace Leech24.Ternary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Counting
variable {p s d : ℕ} {h k : ℤ} {a b r z : ZVec} {N : Submodule ℤ Space} {c : code N}

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def before : ZVec := ![6,-1,-2,-2,-2,-2,-2,-2,-2,-2,4,4,4,4,4,4,4,-3,-3,-3,-3,-3,-3,-3]

theorem before_data : Frame.energy before = 244 ∧ tot before = -4 := by decide +kernel

theorem before_0_244 : (lifts 7 before 0 244).ncard = 1 := by
  rw [count_digit (p := 7) (b := before) (s := 244) (d := 0) (by right;rfl) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

def after : ZVec := ![4,4,4,4,4,4,4,-3,-3,-3,-3,-3,-3,-3,-6,1,-2,-2,-2,-2,-2,-2,-2,-2]

theorem after_data : Frame.energy after = 244 ∧ tot after = -14 := by decide +kernel

theorem after_1_244 : (lifts 7 after 1 244).ncard = 1 := by
  rw [count_digit (p := 7) (b := after) (s := 244) (d := 0) (by right;rfl) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem after_0_244 : (lifts 7 after 0 244).ncard = 0 := by
  rw [count_digit (p := 7) (b := after) (s := 244) (d := 0) (by right;rfl) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem after_0_272 : (lifts 7 after 0 272).ncard = 1 := by
  rw [count_digit (p := 7) (b := after) (s := 272) (d := 2) (by right;rfl) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem after_0_328 : (lifts 7 after 0 328).ncard = 7 := by
  rw [count_digit (p := 7) (b := after) (s := 328) (d := 6) (by right;rfl) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

end
end Leech24.Ternary
