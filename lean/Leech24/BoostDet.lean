import Leech24.OneAxis
import Leech24.UpdateDet

/-!
# The determinant of a scalar matrix with one or two orthogonal rank-one corrections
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

def boost (x : Space) (t : ℝ) : Space →ₗ[ℝ] Space :=
  LinearMap.id + ((innerₗ Space) x).smulRight (t • x)

theorem boost_apply (x : Space) (t : ℝ) (y : Space) :
    boost x t y = y + (t*⟪x,y⟫) • x := by
  simp [boost,innerₗ_apply,smul_smul,mul_comm]

theorem boost_det (x : Space) (t : ℝ) :
    LinearMap.det (boost x t) = 1 + t * q x := by
  rw [boost,rank_one (EuclideanSpace.basisFun Ax ℝ).toBasis,innerₗ_apply,
    real_inner_smul_right,real_inner_self_eq_norm_sq,q]

theorem gram_det (P : Space ≃L[ℝ] Space) :
    LinearMap.det P.toLinearMap ^ 2 = LinearMap.det (Extraction.gram P.toLinearMap) := by
  rw [Extraction.gram,LinearMap.det_comp,det_of_adj (EuclideanSpace.basisFun Ax ℝ),sq]

theorem single_det (ha : 0 < s) (hp : ∀ y z,
    ⟪P y,P z⟫ = s*⟪y,z⟫ + t*⟪x,y⟫*⟪x,z⟫) :
    LinearMap.det P.toLinearMap ^ 2 = s^23 * (s+t*q x) := by
  have he : Extraction.gram P.toLinearMap = s • boost x (t/s) := by
    apply LinearMap.ext; intro y
    apply ext_inner_right ℝ
    intro z
    rw [gram_left,LinearMap.smul_apply,boost_apply,real_inner_smul_left,inner_add_left,
      real_inner_smul_left]
    change ⟪P y,P z⟫ = _
    rw [hp]; field_simp
  rw [gram_det,he,LinearMap.det_smul,Stability.dim24,boost_det]
  field_simp

theorem double_det {v : Space} (ha : 0 < s) (ho : ⟪x,v⟫ = 0) (hp : ∀ y z,
    ⟪P y,P z⟫ = s*⟪y,z⟫ + t*⟪x,y⟫*⟪x,z⟫ + u*⟪v,y⟫*⟪v,z⟫) :
    LinearMap.det P.toLinearMap ^ 2 = s^22 * (s+t*q x)*(s+u*q v) := by
  have he : Extraction.gram P.toLinearMap = s • (boost x (t/s) ∘ₗ boost v (u/s)) := by
    apply LinearMap.ext; intro y
    apply ext_inner_right ℝ
    intro z
    rw [gram_left,LinearMap.smul_apply,LinearMap.comp_apply,boost_apply,boost_apply,
      inner_add_right,real_inner_smul_right,ho,mul_zero,add_zero,real_inner_smul_left,
      inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    change ⟪P y,P z⟫ = _
    rw [hp]; field_simp; ring
  rw [gram_det,he,LinearMap.det_smul,Stability.dim24,LinearMap.det_comp,boost_det,boost_det]
  field_simp

theorem OneAxis.det (h : OneAxis P x s) :
    LinearMap.det P.toLinearMap ^ 2 = (1+delta s)^23 * axial s := by
  have hp : 0 < 1+delta s := by linarith only [(delta_range h.small).1]
  have he (y z) : ⟪P y,P z⟫ =
      (1+delta s)*⟪y,z⟫ + -lossQ s*⟪x,y⟫*⟪x,z⟫ := by rw [h.pair]; ring
  rw [single_det hp he,h.length,← h.small.relation]
  ring

end
end Leech24.Intrusion
