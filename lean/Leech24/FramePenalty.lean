import Leech24.LargestEntry

/-!
# A scaled linear test for the rank defect
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s t u v X Y Z z w D : ℝ}

def energy (X Y Z z : ℝ) :=
  (X*Z+Y^2)/2 + extra z * (X*z^2 + 2*Y*z + Z) + (1-74/100)^2 - 1

def shift (X z : ℝ) := (X/2 + extra z)/50

def proj (X Y Z s : ℝ) := (Z+2*s*Y+s^2*X)/(4*s)-1

theorem energy_upper (hX : X = 24 - 2*Y) (hY : 0 ≤ Y)
    (hz : 0 ≤ z) (hu : z ≤ 21/100) :
    energy X Y Z z - 2*shift X z*proj X Y Z (1/100) + (shift X z)^2 ≤ G Y (loss z) := by
  let a := 12 + extra z
  obtain ⟨hd,he⟩ := extra_range hz hu
  have ha : a ≤ 1237/100 := by unfold a; linarith
  have ht : 376/10000*a + 4/10000*a^2 + (1-74/100)^2 - 1 ≤ -(406/1000) := by
    nlinarith only [ha,mul_nonneg (by unfold a; linarith only [hd] : 0 ≤ a) (sub_nonneg.mpr ha)]
  have hy : -206/10000*a - 376/10000 + 2*extra z*z*(1-z) ≤ -(189/1000) := by
    unfold a
    linarith only [hd,extra_cross hz hu]
  subst X
  unfold energy shift proj G
  unfold a at ht hy
  rw [show (4:ℝ)*(1/100) = 1/25 by norm_num,div_div_eq_mul_div,div_one]
  linarith only [ht,mul_le_mul_of_nonneg_right hy hY,sq_nonneg Y,loss_ident hz]

theorem penalty_lower (hX : X = 24 - 2*Y)
    (hz : 0 ≤ z) (hu : z ≤ 21/100)
    (hZ : z^2/(1+2*z) + (Y-z/(1+2*z))/20 - 23/1600 ≤ Z) :
    P Y (loss z) ≤ proj X Y Z (1/100) - shift X z := by
  unfold P proj shift
  rw [show (4:ℝ)*(1/100) = 1/25 by norm_num,div_div_eq_mul_div,div_one]
  linarith only [hX, hZ, largest_y hz hu, largest_square hz hu,(extra_range hz hu).2]

theorem proj_mono (hs : 0 < s) (hu : s ≤ 1/100)
    (hX : 0 ≤ X) (hZ : X/10000 ≤ Z) :
    proj X Y Z (1/100) ≤ proj X Y Z s := by
  unfold proj
  apply sub_le_sub_right
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  have ht : 0 ≤ Z - s*X/100 := by linarith only [hZ,mul_le_mul_of_nonneg_right hu hX]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) ht]

end
end Leech24.Extraction
