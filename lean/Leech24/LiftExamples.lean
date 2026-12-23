import Leech24.TernaryDigit

/-!
# Full lift counts in B.9.2, including all zero-coordinate changes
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

def b3 : ZVec := ![0,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]

theorem b3_data : Frame.energy b3 = 22 ∧ tot b3 = -22 := by decide +kernel

theorem b3_0_46 : (lifts 3 b3 0 46).ncard = 22 := by
  rw [count_digit (p := 3) (b := b3) (s := 46) (d := 4) (by left;rfl) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem b3_0_58 : (lifts 3 b3 0 58).ncard = 4 := by
  rw [count_digit (p := 3) (b := b3) (s := 58) (d := 6) (by left;rfl) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

def b7 : ZVec := ![2,2,4,4,4,4,4,4,4,-3,6,6,6,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]

theorem b7_data : Frame.energy b7 = 248 ∧ tot b7 = 36 := by decide +kernel

theorem b7_1_276 : (lifts 7 b7 1 276).ncard = 3 := by
  rw [count_digit (p := 7) (b := b7) (s := 276) (d := 2) (by right;rfl) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem b7_1_332 : (lifts 7 b7 1 332).ncard = 8 := by
  rw [count_digit (p := 7) (b := b7) (s := 332) (d := 6) (by right;rfl) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

end
end Leech24.Ternary
