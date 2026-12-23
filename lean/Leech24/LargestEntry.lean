import Leech24.TwoEndpoint

/-!
# Bounds from the largest positive diagonal entry
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s t u v X Y Z z w D : ℝ}

def extra (z : ℝ) := 37 / (100 * (1+z))
def loss (z : ℝ) := z^2 / (1+z)

theorem extra_pos (hz : 0 ≤ z) : 0 < extra z := by unfold extra; positivity

theorem extra_mul (hz : 0 ≤ z) : extra z * (1+z) = 37/100 := by
  unfold extra
  field_simp

theorem extra_range (hz : 0 ≤ z) (hu : z ≤ 21/100) :
    37/121 ≤ extra z ∧ extra z ≤ 37/100 := by
  unfold extra
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr; linarith
  apply (div_le_iff₀ (by positivity)).mpr; linarith

theorem extra_cross (hz : 0 ≤ z) (hu : z ≤ 21/100) :
    2*extra z*z*(1-z) ≤ 102/1000 := by
  apply le_of_mul_le_mul_right _ (show 0 < 1+z by positivity)
  have he := congrArg (fun a : ℝ => 2*a*z*(1-z)) (extra_mul hz)
  dsimp at he
  nlinarith only [he,hu,sq_nonneg (z-21/100)]

theorem loss_bounds (hz : 0 ≤ z) (hu : z ≤ 21/100) :
    0 ≤ loss z ∧ loss z ≤ 365/10000 := by
  unfold loss
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_nonneg hz (sub_nonneg.mpr hu)]

theorem loss_ident (hz : 0 ≤ z) : extra z * z^2 = 37/100 * loss z := by
  unfold extra loss
  field_simp

theorem largest_y (hz : 0 ≤ z) (hu : z ≤ 21/100) : z/(1+2*z) ≤ 148/1000 := by
  apply (div_le_iff₀ (by positivity)).mpr; linarith

theorem largest_square (hz : 0 ≤ z) (hu : z ≤ 21/100) :
    852/1000 * loss z ≤ z^2/(1+2*z) := by
  have hh : 852/1000*(1+2*z) ≤ 1+z := by linarith
  unfold loss
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg z)]

theorem extra_monotone (hX : 0 ≤ X) (hZ : Z ≤ 2*Y)
    (hv : 0 ≤ v) (hvz : v ≤ z) :
    extra v*(X*v^2 + 2*Y*v + Z) ≤ extra z*(X*z^2 + 2*Y*z + Z) := by
  have hz : 0 ≤ z := hv.trans hvz
  unfold extra
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hvz)
    (show 0 ≤ X*(z+v+z*v) + (2*Y-Z) from add_nonneg (by positivity) (sub_nonneg.mpr hZ))]

end
end Leech24.Extraction
