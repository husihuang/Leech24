import Leech24.GramBasis

/-!
# The diagonal trace and square sums in an eigenbasis
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {F : Space →ₗ[ℝ] Space} {b : OrthonormalBasis Ax ℝ Space} {r : Ax → ℝ}

theorem standard_basis (i : Ax) : EuclideanSpace.basisFun Ax ℝ i = basisVec i := by
  ext j
  rw [basis_at,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]

theorem Diagonalizes.error_map (h : Diagonalizes F b r) (x : Space) :
    Leech24.moment b (fun i => r i - 1) x = gram F x - x := by
  rw [← h.moment]
  conv => rhs; rhs; rw [← b.sum_repr x]
  rw [Leech24.moment,Leech24.moment,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [b.repr_apply_apply,← sub_smul,sub_mul,one_mul]

theorem Diagonalizes.trace (h : Diagonalizes F b r) :
    ∑ i, (r i - 1) = traceH F := by
  have he := Leech24.moment_trace b (fun i => r i - 1) (EuclideanSpace.basisFun Ax ℝ)
  have hb (i : Ax) : q (b i) = 1 := by simp [q,b.norm_eq_one]
  have hs (x : Space) : ⟪x,x⟫ = q x := real_inner_self_eq_norm_sq x
  simp only [h.error_map,standard_basis,hb,mul_one,inner_sub_right,gram_right,
    hs,basis_norm] at he
  exact he.symm

theorem Diagonalizes.frob (h : Diagonalizes F b r) :
    ∑ i, (r i - 1)^2 = frobSq F := by
  have he := moment_square b (fun i => r i - 1) (EuclideanSpace.basisFun Ax ℝ)
  have hb := orthonormal_iff_ite.mp b.orthonormal
  have hh (i : Ax) :
      ∑ j, (r i - 1)*(r j - 1)*⟪b i,b j⟫^2 = (r i - 1)^2 := by
    simp [hb,ite_pow,mul_ite,sq]
  simp only [h.error_map,standard_basis,hh] at he
  rw [← he,frobSq,q,← real_inner_self_eq_norm_sq,tensor_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [q_coord]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coord_right (gram F (basisVec i) - basisVec i) j,inner_sub_left,gram_left,err_apply,sq]

theorem Diagonalizes.range (h : Diagonalizes F b r) (hw : MetricWindow F)
    (i : Ax) : 49/100 ≤ r i ∧ r i ≤ 175/100 := by
  have hs := hw.spectral (b i)
  rw [h.axis,show q (b i) = 1 by simp [q,b.norm_eq_one]] at hs
  have ht := Finset.single_le_sum (f := fun j => (r j-1)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [h.frob] at ht
  exact ⟨by linarith only [hs],by nlinarith only [ht,hw.frob]⟩

end
end Leech24.Extraction
