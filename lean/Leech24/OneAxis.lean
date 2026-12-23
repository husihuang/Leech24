import Leech24.IntrusionScore

/-!
# Realization of the form in (F16) and the exact trace and axial eigenvalue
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

def perturb (s : ℝ) (x : Space) : Tensor :=
  delta s • identTensor - lossQ s • momentVec x

structure OneAxis (P : Space ≃L[ℝ] Space) (x : Space) (s : ℝ) : Prop where
  small : Small s
  length : q x = lengthSq s
  error : err P.toLinearMap = perturb s x

theorem delta_range (hs : Small s) : 0 ≤ delta s ∧ delta s ≤ 1/32 := by
  unfold delta
  exact ⟨by positivity,by linarith only [pow_le_pow_left₀ hs.pos.le hs.le 2]⟩

theorem unit_tensor_bound : ‖identTensor‖ ≤ 5 := by
  have hh := ident_norm
  rw [real_inner_self_eq_norm_sq] at hh
  nlinarith only [hh]

theorem one_axis (hs : Small s) (hx : q x = lengthSq s) :
    ∃ P : Space ≃L[ℝ] Space, OneAxis P x s := by
  have he : Sym (perturb s x) :=
    (sym_ident.mul (delta s)).sub ((sym_point x).mul (lossQ s))
  have hh : ‖perturb s x‖ < 1 := by
    unfold perturb
    apply lt_of_le_of_lt (norm_sub_le _ _)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (delta_range hs).1,
      Real.norm_of_nonneg hs.loss_bounds.1.le,point_norm]
    have h₁ := mul_le_mul (delta_range hs).2 unit_tensor_bound (norm_nonneg _) (by norm_num)
    have h₂ := mul_le_mul hs.loss_bounds.2 (hx.trans_le hs.sq_range.2) (q_nonneg _) (by norm_num)
    linarith only [h₁,h₂]
  obtain ⟨P,hP⟩ := realize_error he hh
  exact ⟨P,hs,hx,hP⟩

namespace OneAxis
variable (h : OneAxis P x s)
include h

theorem eval (y : Space) :
    q (P y) = (1+delta s)*q y - lossQ s*⟪x,y⟫^2 := by
  have hh := moment_error P.toLinearMap y
  rw [h.error,perturb,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    tensor_sq,real_inner_comm (momentVec y),Frame.moment_trace,Frame.dev] at hh
  change _ = q (P y) - q y at hh
  linarith only [hh]

theorem pair (y z : Space) :
    ⟪P y,P z⟫ = (1+delta s)*⟪y,z⟫ - lossQ s*⟪x,y⟫*⟪x,z⟫ := by
  have he := h.eval (y+z)
  rw [map_add,q_add,q_add,inner_add_right,h.eval,h.eval] at he
  linarith only [he]

theorem axis (y : Space) : ⟪P x,P y⟫ = axial s*⟪x,y⟫ := by
  rw [h.pair,real_inner_self_eq_norm_sq,← q,h.length,← h.small.relation]
  ring

theorem self : q (P x) = axial s*lengthSq s := by
  rw [q,← real_inner_self_eq_norm_sq,h.axis,real_inner_self_eq_norm_sq,← q,h.length]

theorem lower (y : Space) : axial s * q y ≤ q (P y) := by
  rw [h.eval,← h.small.relation,← h.length]
  linarith only [mul_le_mul_of_nonneg_left (inner_sq_le x y) h.small.loss_bounds.1.le]

theorem trace : traceH P.toLinearMap = total s := by
  rw [← err_trace,h.error,perturb,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    ident_norm,Frame.moment_trace,h.length]
  have hh := h.small.relation
  unfold total delta
  unfold delta axial at hh
  linarith only [hh]

end OneAxis

end
end Leech24.Intrusion
