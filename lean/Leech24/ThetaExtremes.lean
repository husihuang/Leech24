import Leech24.AuxiliaryRecipe

/-!
# From normalized intervals to the three physical radial regions
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

namespace Recipe
variable {R : Recipe}

theorem Verified.segment (h : R.Verified A)
    (hs : R.Segment A c a b) (hl : (a:ℝ) ≤ x/R.b) (hu : x/R.b ≤ b) :
    phi A.primal (x/R.b) + c + psi x R.l ≤ 0 := by
  have hd := hs (x/R.b) hl hu
  rw [response_eq,mul_div_cancel₀ _ h.pos.ne'] at hd
  have hm := mul_le_mul_of_nonneg_right hd (Real.exp_pos (-(p₀*(x/R.b)))).le
  have he : exp (p₀*(x/R.b))*exp (-(p₀*(x/R.b))) = 1 := by rw [← Real.exp_add]; simp
  rw [add_mul,add_mul,mul_assoc (c:ℝ),he,mul_one,mul_right_comm (exp _),he,one_mul,zero_mul] at hm
  rw [h.pair.toValid.phi]
  exact hm

theorem Verified.far (h : R.Verified A) (hx : 38 ≤ x/R.b) :
    phi A.primal (x/R.b) + psi x R.l ≤ 0 := by
  have hd := decreasing_le h.decay (show 0 ≤ x/R.b by linarith)
  rw [h.norm,Rat.cast_one,response_eq,mul_div_cancel₀ _ h.pos.ne'] at hd
  have hu := h.pair.upper (x/R.b) (by simpa using hx)
  norm_num at hu
  have hv := mul_le_mul_of_nonneg_right
    (show A.P (x/R.b) + exp (p₀*(x/R.b))*psi x R.l ≤ 0 by linarith) (Real.exp_pos (-(p₀*(x/R.b)))).le
  rw [add_mul,mul_right_comm (exp _),← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,zero_mul] at hv
  rw [h.pair.toValid.phi]
  exact hv

end Recipe
end
end Leech24.Auxiliary
