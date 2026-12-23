import Leech24.ShortMoment

/-!
# The Hilbert–Schmidt norm of the deviation of the recovered moment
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

variable {s : Finset Space} {A B : Space →ₗ[ℝ] Space}
  {i : Ax} {u : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}

def opTrace (A : Space →ₗ[ℝ] Space) := ∑ i, ⟪A (basisVec i),basisVec i⟫

theorem opTrace_mul (A B : Space →ₗ[ℝ] Space) : opTrace (A ∘ₗ B) = opTrace (B ∘ₗ A) := by
  have ht (F G : Space →ₗ[ℝ] Space) (i : Ax) :
      ⟪F (G (basisVec i)),basisVec i⟫ =
        ∑ j, ⟪G (basisVec i),basisVec j⟫ * ⟪F (basisVec j),basisVec i⟫ := by
    rw [← LinearMap.adjoint_inner_right,← (EuclideanSpace.basisFun Ax ℝ).sum_inner_mul_inner]
    simp only [standard_basis,LinearMap.adjoint_inner_right]
  simp only [opTrace,LinearMap.comp_apply,ht]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

def errorSq (A : Space →ₗ[ℝ] Space) := ∑ i, q (A (basisVec i) - basisVec i)
def recoveredDistance (s : Finset Space) := sqrt (errorSq (momentMap s))

theorem error_gram (A : Space →ₗ[ℝ] Space) :
    errorSq (gram A) = frobSq A := by
  rw [errorSq,frobSq,q,← real_inner_self_eq_norm_sq,tensor_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [q_coord]
  exact sum_congr rfl fun j _ => by
    rw [← coord_right (gram A (basisVec i) - basisVec i) j,inner_sub_left,gram_left,err_apply,sq]

theorem error_trace (ha : A.IsSymmetric) :
    errorSq A = opTrace (A ∘ₗ A) - 2*opTrace A + 24 := by
  have hs (i : Ax) : q (A (basisVec i)) = ⟪A (A (basisVec i)),basisVec i⟫ := by
    rw [ha,real_inner_self_eq_norm_sq]; rfl
  simp only [errorSq,q_sub,hs,basis_norm,sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul,opTrace,LinearMap.comp_apply]
  norm_num [Ax]

theorem error_eq (A : Space →ₗ[ℝ] Space) :
    errorSq (A ∘ₗ LinearMap.adjoint A) = frobSq A := by
  let B := LinearMap.adjoint A
  have h1 : (A ∘ₗ B).IsSymmetric := by
    intro x y
    change ⟪A (B x),y⟫ = ⟪x,A (B y)⟫
    rw [← LinearMap.adjoint_inner_right,← LinearMap.adjoint_inner_left A (B y) x]
  have h2 : (gram A).IsSymmetric := fun x y => (gram_left A x y).trans (gram_right A x y).symm
  rw [← error_gram,error_trace h1,error_trace h2,opTrace_mul A B]
  have he : opTrace ((A ∘ₗ B) ∘ₗ (A ∘ₗ B)) = opTrace (gram A ∘ₗ gram A) :=
    opTrace_mul A (B ∘ₗ A ∘ₗ B)
  rw [he]
  rfl

omit [IsZLattice ℝ L] in
theorem distance_from_short (h : Carries P L) (he : distortion P ≤ 1/10) :
    recoveredDistance (shortSet L) = distortion P := by
  rw [recoveredDistance,moment_identity h he,error_eq,← distortion_sq,
    Real.sqrt_sq (distortion_nonneg _)]

end
end Leech24.Stability
