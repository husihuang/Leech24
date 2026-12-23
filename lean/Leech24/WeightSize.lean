import Leech24.IntrusionWeights

/-!
# The norm of a displacement estimated from any nonnegative weight system
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

variable {w : Fin r → Fin n → ℝ} {μ a : ℝ}

omit [NeZero r] in
theorem weight_identity (w : Fin r → Fin n → ℝ) :
    ∑ j, ∑ i, w j i = (n:ℝ)*Hole.cost w := by
  have hp := len_pos n
  rw [Hole.cost,Fintype.card_fin,← sum_div,mul_div_cancel₀ _ hp.ne']

omit [NeZero n] [NeZero r] in
theorem cost_nonneg (hw : ∀ j i, 0 ≤ w j i) : 0 ≤ Hole.cost w :=
  sum_nonneg fun j _ => div_nonneg (sum_nonneg fun i _ => hw j i) (by positivity)

omit [NeZero r] in
theorem response_le (H : Hole Standard.Λ (Fin r) (Fin n)) (hw : ∀ j i, 0 ≤ w j i)
    (x : Space) : H.response w x ≤ (n:ℝ)*Hole.cost w * (‖x‖ * sqrt 2) := by
  rw [← weight_identity,Hole.response,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw j i)
  have he : ‖H.y j i‖ = sqrt 2 := by
    rw [← H.radius j i,q,Real.sqrt_sq (norm_nonneg _)]
  exact (real_inner_le_norm _ _).trans_eq (by rw [he])

omit [NeZero r] in
theorem shift_size (hp : 0 < a) (hμ : 0 < μ) (hl : ∀ y, a*q y ≤ q (P y))
    (hw : ∀ j i, 0 ≤ w j i)
    (he : ∀ y, 2*⟪P y,d⟫ = μ*H.response w y) :
    2*sqrt a*‖d‖ ≤ μ*n*Hole.cost w*sqrt 2 := by
  have hc := cost_nonneg hw
  by_cases hz : d = 0
  · rw [hz,norm_zero,mul_zero]; positivity
  let x := P.symm d
  have hx : P x = d := P.apply_symm_apply d
  have hv : sqrt a * ‖x‖ ≤ ‖d‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,Real.sq_sqrt hp.le]
    exact (hl x).trans_eq (by rw [hx,q])
  have hh := he x
  rw [hx,real_inner_self_eq_norm_sq] at hh
  have ha := hh.trans_le (mul_le_mul_of_nonneg_left (response_le H hw x) hμ.le)
  have hb := mul_le_mul_of_nonneg_left hv (show 0 ≤ μ*n*Hole.cost w*sqrt 2 by positivity)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  linarith only [hb,mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg a)]

end
end Leech24.Intrusion
