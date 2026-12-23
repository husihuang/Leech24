import Leech24.RootCoefficient

/-!
# The root moment law in every even unimodular lattice of rank 24
-/
namespace Leech24.HarmonicTheta
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Gaussian Coordinates Cover
open Real (pi)
open Complex (I)
variable {L : Submodule ℤ Space} {w : ℂ} {d : Ax → ℝ}
  {B : OrthonormalBasis Ax ℝ Space} {t : ℝ} {x : Space}
variable [DiscreteTopology L]

def axisWeight (i : Ax) : ℝ := (if i = 0 then 24 else 0) - 1

theorem trace_free : ∑ i, axisWeight i = 0 := by
  simp [axisWeight,Finset.sum_sub_distrib,Ax]

theorem axis_value (B : OrthonormalBasis Ax ℝ Space) (y : Space) :
    diagQ (ofONB B) axisWeight y = 24 * ⟪B 0,y⟫^2 - q y := by
  have he : (ofONB B).coord y 0 = ⟪B 0,y⟫ := B.repr_apply_apply y 0
  rw [diagQ,(ofONB B).q_eq]
  simp [axisWeight,sub_mul,Finset.sum_sub_distrib,ite_mul,he]

theorem unit_moment (h : Unimodular L) (hx : ‖x‖ = 1) :
    ∑ y ∈ roots L, ⟪x,y⟫^2 = 2 * cox L := by
  let b := EuclideanSpace.basisFun Ax ℝ
  let B := b.map (Submodule.span ℝ {b 0 - x})ᗮ.reflection
  have hb : B 0 = x := by
    unfold B
    rw [OrthonormalBasis.map_apply]
    exact Submodule.reflection_sub (by rw [hx,b.norm_eq_one])
  have he : (∑ y ∈ roots L, (24 * ⟪x,y⟫^2 - 2)) = 0 := by
    rw [← zero_moment h B trace_free]
    exact Finset.sum_congr rfl fun y hy => by rw [axis_value,hb,(Cover.root_mem.mp hy).2]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at he
  unfold cox
  linarith

theorem root_moment : RootMomentLaw := by
  intro L inst h u
  by_cases hu : u = 0
  · simp [hu]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have he := unit_moment h (x := ‖u‖⁻¹ • u) (by simp [norm_smul,hn])
  simp only [real_inner_smul_left,mul_pow,← Finset.mul_sum,inv_pow] at he
  rw [← div_eq_inv_mul,div_eq_iff (pow_ne_zero 2 hn)] at he
  exact he

end
end Leech24.HarmonicTheta
