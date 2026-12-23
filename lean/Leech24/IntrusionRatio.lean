import Leech24.IntrusionPacking
import Leech24.Allowable

/-!
# The anisotropy of the deformation and the strict equalizing-center comparison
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

namespace OneAxis
variable (h : OneAxis P x s)
include h

theorem anisotropy_formula :
    anisotropy P = sqrt (23/24)*(1+delta s-axial s) := by
  have hi : q identTensor = 24 := by
    rw [q,← real_inner_self_eq_norm_sq,ident_norm]
  have hr : 1+delta s-axial s = lossQ s*lengthSq s :=
    by linarith only [h.small.relation]
  have hh : 0 ≤ lengthSq s := h.length ▸ q_nonneg x
  rw [hr]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg h.small.loss_bounds.1.le hh))).mp
  rw [traceless_eq,← q,remove_sq,h.error,perturb,q_sub,q_smul,q_smul,hi,
    point_sq,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (momentVec x),Frame.moment_trace,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left,Frame.moment_trace,
    ident_norm,h.length,mul_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem relative :
    relativeSize P = sqrt (23/24)*(1+delta s-axial s)/(1+total s/24) := by
  rw [relativeSize,h.anisotropy_formula,lambda,h.trace]

theorem small_ratio : relativeSize P < 4*s^2 := by
  rw [relativeSize,div_lt_iff₀ (lambda_pos P),h.anisotropy_formula]
  have hp : 0 < 1+delta s-axial s := by
    have he := mul_pos h.small.loss_bounds.1
      (show 0 < lengthSq s by linarith only [h.small.sq_range.1])
    linarith only [he,h.small.relation]
  have hh : sqrt (23/24) ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hz : 1+delta s-axial s < 4*s^2 := by
    unfold delta axial
    linarith only [pow_pos h.small.pos 4]
  refine lt_of_le_of_lt (mul_le_of_le_one_left hp.le hh) (hz.trans_le ?_)
  apply le_mul_of_one_le_right (by positivity)
  rw [lambda,h.trace]
  linarith only [h.small.trace_bounds.1]

end OneAxis

theorem ratio_numbers (hf : Family r n) (a : Fin r) :
    4*param n 2^2 < allowance n (atom a) := by
  have hp := hf.allowance_pos (atom_prob a)
  by_contra! h
  have ht := pow_le_pow_left₀ hp.le h 2
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [(constants7 a).2.2.2.2.2] at ht; norm_num [param] at ht
  · rw [(constants9 a).2.2.2.2.2] at ht; norm_num [param] at ht
  rw [(constants25 a).2.2.2.2.2] at ht; norm_num [param] at ht

theorem contrast (hf : Family r n) (hg : IsGram H.y) (hx : Level H x 2) :
    let s := param n 2
    ∃ (P : Space ≃L[ℝ] Space) (d : Space), OneAxis P x s ∧
      Packing.packingRadius (Stability.deform P) = 1 ∧
      relativeSize P < 4*s^2 ∧ Equalizes H P d ∧
      (∀ y, Outer H y → ∀ a i, distanceSq P d (H.y a i) < distanceSq P d y) ∧
      distanceSq P (shift P x s) x < 2 ∧
      ∀ y, H.center+y ∈ Standard.Λ → y ≠ x →
        2+4*s^4 ≤ distanceSq P (shift P x s) y - q (shift P x s) := by
  have hu : 7*2 ≤ 2*n := by unfold Family at hf; omega
  have hs := param_small (by decide) hu
  obtain ⟨P,h⟩ := one_axis hs (param_length hx)
  obtain ⟨d,hd,_⟩ := hf.center hg P
  refine ⟨P,d,h,h.packing hx (by omega),h.small_ratio,hd,fun y hy a i => ?_,h.eq_F17 hx.1.1⟩
  have he := h.small_ratio.trans (ratio_numbers hf a)
  rw [hd a i]
  exact (hf.all_cycles hg hd he.le hy).2 he

end
end Leech24.Intrusion
