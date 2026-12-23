import Leech24.IntrusionWeights
import Leech24.FirstWitness

/-!
# The signed example has unchanged packing radius and a sharp lower eigenvalue
-/
namespace Leech24.SignedWeights
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

open Intrusion Frame.Shell
variable {S : Strain P} {j : Fin r → Fin n} {a : Fin r} {i : Fin n}

def perturbation : Tensor :=
  (3/220:ℝ) • identTensor - (6/220:ℝ) • momentVec (basisVec 2)

def ExampleMap (P : Space ≃L[ℝ] Space) := err P.toLinearMap = perturbation

theorem realize : ∃ P, ExampleMap P := by
  have hs : Sym perturbation :=
    (sym_ident.mul _).sub ((sym_point _).mul _)
  apply realize_error hs
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  rw [norm_smul,norm_smul,point_norm,basis_norm,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/220),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6/220)]
  linarith only [unit_tensor_bound]

theorem coord_bound (hy : y ∈ Standard.Λ) (hq : q y = 4) :
    (y 2)^2 ≤ 2 := by
  have h₁ := standard_hole 2 y hy
  have h₂ := standard_hole 2 (-y) (Standard.Λ.neg_mem hy)
  rw [axisHole,q_sub,q_smul,Real.sq_sqrt (by norm_num),basis_norm,hq,
    real_inner_smul_left,coord_left] at h₁
  rw [axisHole,q_sub,q_smul,Real.sq_sqrt (by norm_num),basis_norm,q_neg,hq,
    inner_neg_right,real_inner_smul_left,coord_left] at h₂
  have hh : |sqrt 2 * y 2| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (by norm_num)] at he
  linarith only [he]

namespace ExampleMap

variable (h : ExampleMap P)
include h

theorem eval (y : Space) :
    q (P y) = (223/220)*q y - (6/220)*(y 2)^2 := by
  have hh := moment_error P.toLinearMap y
  unfold ExampleMap at h
  rw [h,perturbation,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    tensor_sq,coord_left,real_inner_comm (momentVec y),Frame.moment_trace,Frame.dev] at hh
  change _ = q (P y) - q y at hh
  linarith only [hh]

theorem pair (y z : Space) :
    ⟪P y,P z⟫ = 223/220*⟪y,z⟫ - 6/220*y 2*z 2 := by
  have he := h.eval (y+z)
  rw [map_add,q_add,q_add,PiLp.add_apply,h.eval,h.eval] at he
  linarith only [he]

theorem lower (y : Space) : 217/220*q y ≤ q (P y) := by
  have hh := inner_sq_le (basisVec 2) y
  rw [coord_left,basis_norm] at hh
  rw [h.eval]
  linarith only [hh]

theorem attained : q (P (basisVec 2)) = 217/220 := by
  rw [h.eval,basis_norm,basis_at,if_pos rfl]
  norm_num

theorem trace : traceH P.toLinearMap = 3/10 := by
  unfold ExampleMap at h
  rw [← err_trace,h,perturbation,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,ident_norm,Frame.moment_trace,basis_norm]
  norm_num

theorem packs : PackingMap P := by
  intro y hy hn
  by_cases he : y ∈ shell4
  · have hq := (mem_sphere.mp he).2
    rw [h.eval,hq]
    linarith only [coord_bound hy hq]
  linarith only [Stability.shell_gap hy hn he,h.lower y]

theorem packing : Packing.packingRadius (Stability.deform P) = 1 := by
  let y := sqrt 2 • (basisVec 2 - basisVec 0)
  have hy : y ∈ shell4 := by
    simpa [y,basisVec] using (Stability.difference_num 2 (by decide)).mem
  obtain ⟨hm,hq⟩ := mem_sphere.mp hy
  refine unchanged_minimum h.packs ⟨y,hm,?_⟩
  have he : y 2 = sqrt 2 := by norm_num [y,basis_at,show (2:Ax) ≠ 0 by decide]
  rw [h.eval,hq,he,Real.sq_sqrt (by norm_num)]
  norm_num

end ExampleMap

end
end Leech24.SignedWeights
