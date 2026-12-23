import Leech24.ShortSet

/-!
# Computing the pushed-forward Gram operator from the short set
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

open Frame.Shell Rigidity Extraction
variable {v w : Space}

def momentMap (s : Finset Space) : Space →ₗ[ℝ] Space :=
  (1/32760 : ℝ) • ∑ v ∈ s, ((innerₗ Space) v).smulRight v

theorem momentMap_inner (s : Finset Space) (x y : Space) :
    ⟪momentMap s x,y⟫ = (1/32760 : ℝ) * ∑ v ∈ s, ⟪v,x⟫ * ⟪v,y⟫ := by
  simp only [momentMap,LinearMap.smul_apply,LinearMap.sum_apply,real_inner_smul_left,
    sum_inner,LinearMap.smulRight_apply,innerₗ_apply]

theorem moment_symm (s : Finset Space) : (momentMap s).IsSymmetric := by
  intro x y
  rw [real_inner_comm (momentMap s y) x,momentMap_inner,momentMap_inner]
  exact congrArg _ (sum_congr rfl (fun _ _ => mul_comm _ _))

theorem mixed_shell (x y : Space) :
    ∑ v ∈ shell4, ⟪v,x⟫ * ⟪v,y⟫ = 32760 * ⟪x,y⟫ := by
  have h (z : Space) : ∑ v ∈ shell4, ⟪v,z⟫^2 = 32760*q z := by
    simpa only [pow_one] using (even_moments star_golay z).1
  have he := h (x+y)
  simp only [inner_add_right,add_sq,sum_add_distrib,mul_assoc,← mul_sum,h,q_add] at he
  linarith only [he]

omit [IsZLattice ℝ L] in
theorem moment_identity (h : Carries P L) (he : distortion P ≤ 1/10) :
    momentMap (shortSet L) = P.toLinearMap ∘ₗ LinearMap.adjoint P.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [momentMap_inner,short_image h he,sum_image P.injective.injOn]
  change (1/32760:ℝ) * ∑ v ∈ shell4, ⟪P.toLinearMap v,x⟫ * ⟪P.toLinearMap v,y⟫ = _
  simp only [← LinearMap.adjoint_inner_right,LinearMap.comp_apply,mixed_shell]
  ring

end
end Leech24.Stability
