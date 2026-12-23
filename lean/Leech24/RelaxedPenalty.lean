import Leech24.RelaxedEndpoints

/-!
# A penalty test with the enlarged bound on the support point
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s t u v X Y Z z w D : ℝ}

def room (s : ℝ) := s + 1/2000000

theorem room_pos (hs : 0 < s) : 0 < room s := by unfold room; linarith

def shift (X z : ℝ) := 2 * room (1/100) * (X/2 + extra z)

def proj (X Y Z s : ℝ) := (Z+2*s*Y+s^2*X)/(4*room s)-1

theorem endpoint_div (v : ℝ) : v / (4*room (1/100)) = v * 500000/20001 := by
  unfold room; ring

theorem energy_upper (hX : X = 24 - 2*Y) (hY : 0 ≤ Y)
    (hz : 0 ≤ z) (hu : z ≤ 0.210014) :
    energy X Y Z z - 2*shift X z*proj X Y Z (1/100) + (shift X z)^2 ≤ G Y (loss z) := by
  let a := 12 + extra z
  obtain ⟨hd,he⟩ := extra_range hz hu
  have ha : a ≤ 1237/100 := by unfold a; linarith
  have ht : (4*room (1/100)-24/10000)*a + 4*(room (1/100))^2*a^2 +
      (1-74/100)^2 - 1 ≤ -(406/1000) := by
    unfold room
    nlinarith only [ha,mul_nonneg (by unfold a; linarith only [hd] : 0 ≤ a) (sub_nonneg.mpr ha)]
  have hy : -(2/100-2/10000+8*(room (1/100))^2)*a + 24/10000-4*room (1/100) +
      2*extra z*z*(1-z) ≤ -(189/1000) := by
    unfold a room
    linarith only [hd,extra_cross hz hu]
  subst X
  unfold energy shift proj G
  rw [endpoint_div]
  unfold a at ht hy
  unfold room at ht hy ⊢
  linarith only [ht,mul_le_mul_of_nonneg_right hy hY,sq_nonneg Y,loss_ident hz]

theorem penalty_lower (hX : X = 24 - 2*Y) (hy : 0 ≤ Y)
    (hz : 0 ≤ z) (hu : z ≤ 0.210014)
    (hZ : z^2/(1+2*z) + (Y-z/(1+2*z))/20 - 23/1600 ≤ Z) :
    P Y (loss z) ≤ proj X Y Z (1/100) - shift X z := by
  unfold P proj shift
  rw [endpoint_div]
  unfold room
  linarith only [hX,hy,hZ,largest_y hz hu,largest_square hz hu,(extra_range hz hu).2,
    (loss_bounds hz hu).1]

theorem proj_mono (hs : 0 < s) (hu : s ≤ 1/100)
    (hX : X = 24 - 2*Y) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hZ : 0.0025 ≤ Z) :
    proj X Y Z (1/100) ≤ proj X Y Z s := by
  unfold proj room
  apply sub_le_sub_right
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  have ht : 0 ≤ Z - 2/2000000*Y - (s/100+(s+1/100)/2000000)*X := by
    linarith only [hZ,hX,hx,hy,mul_le_mul_of_nonneg_right hu hx]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) ht]

end
end Leech24.Extraction.Flexible
