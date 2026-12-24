import Leech24.FrameCompletion

/-!
# Monotonicity of (14), with no sign restriction on the auxiliary lower bound
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset
variable {s r X Y Z Z' z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem argument_eq (X Y Z z : ℝ) (hs : 0 < s) :
    argument X Y Z z s = Z/(4*s) + Y/2 - 1 - s*(3*X/4 + 2*extra z) := by
  unfold argument coefficient proj
  field_simp
  ring

theorem first_diff (X Y z s r : ℝ) :
    firstPart X Y z r - firstPart X Y z s =
      (r-s)*(X+2*extra z)*(2-Y+(s+r)/2*(X+4*extra z)) := by
  unfold firstPart coefficient
  ring

theorem argument_antitone (hx : 0 ≤ X) (hz : 0 ≤ z)
    (hs : 0 < s) (hr : s ≤ r) (hZ : 0 ≤ Z) :
    argument X Y Z z r ≤ argument X Y Z z s := by
  have ha := extra_pos hz
  rw [argument_eq X Y Z z (hs.trans_le hr),argument_eq X Y Z z hs]
  gcongr

theorem argument_nonpos (hx : 0 ≤ X) (hy : Y ≤ 2) (hz : 0 ≤ z)
    (hs : 0 < s) (hZ : Z ≤ 0) : argument X Y Z z s ≤ 0 := by
  rw [argument_eq X Y Z z hs]
  have h₁ := div_nonpos_of_nonpos_of_nonneg hZ (show 0 ≤ 4*s by positivity)
  have ha := extra_pos hz
  have h₂ : 0 ≤ s*(3*X/4 + 2*extra z) := by positivity
  linarith only [h₁,h₂,hy]

theorem positive_part_antitone (hx : 0 ≤ X) (hy : Y ≤ 2) (hz : 0 ≤ z)
    (hs : 0 < s) (hr : s ≤ r) (Z : ℝ) :
    max (argument X Y Z z r) 0 ≤ max (argument X Y Z z s) 0 := by
  rcases le_total 0 Z with h|h
  · exact max_le_max (argument_antitone hx hz hs hr h) le_rfl
  rw [max_eq_right (argument_nonpos hx hy hz (hs.trans_le hr) h)]
  exact le_max_right _ _

theorem monotone14 (hx : 0 ≤ X) (hy : Y ≤ 2) (hz : 0 ≤ z)
    (hs : 0 < s) (hr : s ≤ r) (Z : ℝ) :
    remainder14 X Y Z z s ≤ remainder14 X Y Z z r := by
  have h₀ := extra_pos hz
  have h₁ : 0 ≤ 2-Y := sub_nonneg.mpr hy
  have h₂ : 0 ≤ r-s := sub_nonneg.mpr hr
  have h₃ := hs.trans_le hr
  have hm : firstPart X Y z s ≤ firstPart X Y z r := by
    rw [← sub_nonneg,first_diff]
    positivity
  exact sub_le_sub hm
    (pow_le_pow_left₀ (le_max_right _ _) (positive_part_antitone hx hy hz hs hr Z) 2)

end
end Leech24.Extraction
