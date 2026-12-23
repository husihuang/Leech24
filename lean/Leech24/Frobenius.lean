import Leech24.ModelDual

/-!
# A finite second-moment inequality for the Gram error
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



abbrev Tensor := EuclideanSpace ℝ (Ax × Ax)
def momentVec (x : Space) : Tensor := WithLp.toLp 2 (fun p => x p.1 * x p.2)

theorem coords_inner (x y : Space) : ⟪x,y⟫ = ∑ i, x i*y i := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rfl

theorem tensor_inner (M K : Tensor) : ⟪M,K⟫ = ∑ i, ∑ j, M (i,j)*K (i,j) := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
    dotProduct,Fintype.sum_prod_type]
  rfl

theorem tensor_sq (x y : Space) : ⟪momentVec x,momentVec y⟫ = ⟪x,y⟫^2 := by
  rw [tensor_inner,coords_inner,sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x i*x j*(y i*y j) = _
  ring

theorem basis_at (i j : Ax) : basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec,unitZ,Pi.single_apply]

theorem basis_sum (x : Space) : ∑ i, x i • basisVec i = x := by
  have hb : basisVec = ⇑(EuclideanSpace.basisFun Ax ℝ) := by
    ext i j
    rw [basis_at,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  rw [hb]
  exact (EuclideanSpace.basisFun Ax ℝ).sum_repr x

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def err (F : Space →ₗ[ℝ] V) : Tensor :=
  WithLp.toLp 2 (fun p =>
    ⟪F (basisVec p.1),F (basisVec p.2)⟫ - ⟪basisVec p.1,basisVec p.2⟫)

def frobSq (F : Space →ₗ[ℝ] V) := q (err F)
def dev (F : Space →ₗ[ℝ] V) (x : Space) := q (F x) - q x

theorem gram_sum (F : Space →ₗ[ℝ] V) (x y : Space) :
    ⟪F x,F y⟫ = ∑ i, ∑ j, ⟪F (basisVec i),F (basisVec j)⟫*(x i*y j) := by
  have hx : F x = ∑ i, x i • F (basisVec i) := by
    simp only [← map_smul,← map_sum,basis_sum]
  have hy : F y = ∑ i, y i • F (basisVec i) := by
    simp only [← map_smul,← map_sum,basis_sum]
  rw [hx,hy,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right]
  ring

theorem moment_error (F : Space →ₗ[ℝ] V) (x : Space) :
    ⟪err F,momentVec x⟫ = dev F x := by
  rw [tensor_inner,dev,q,q,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    gram_sum,show ⟪x,x⟫ = _ from gram_sum (LinearMap.id : Space →ₗ[ℝ] Space) x x,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul]
  rfl

theorem frobenius_bound {X : Type*} (F : Space →ₗ[ℝ] V) (s : Finset X) (x : X → Space) :
    (∑ i ∈ s, dev F (x i))^2 ≤ frobSq F * ∑ i ∈ s, ∑ j ∈ s, ⟪x i,x j⟫^2 := by
  have h := real_inner_mul_inner_self_le (err F) (∑ i ∈ s, momentVec (x i))
  rw [real_inner_self_eq_norm_sq,inner_sum,sum_inner] at h
  simp only [inner_sum,moment_error,tensor_sq] at h
  rw [sq]
  exact h

end
end Leech24.Frame
