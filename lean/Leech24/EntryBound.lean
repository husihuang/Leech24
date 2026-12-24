import Leech24.FrameEntries

/-!
# An entrywise quadratic-form bound for arbitrary real vectors
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V}

theorem weighted_entry (hN : ExactGrid N) (hF : LargeImage N F) (x : Space) (i j : Ax) :
    err F (i,j)*(x i*x j) ≤
      (|x i| * (extra F j*|x j|)+(extra F i*|x i|)*|x j|)/2 := by
  by_cases hi : i = j
  · subst j
    have he : err F (i,i) ≤ extra F i := by
      rw [err_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
      change q (F (basisVec i))-q (basisVec i) ≤ _
      rw [basis_norm]
      linarith only [diag_le F i]
    calc
      _ ≤ extra F i*(x i*x i) := mul_le_mul_of_nonneg_right he (mul_self_nonneg _)
      _ = (extra F i)*|x i|^2 := by rw [sq_abs,sq]
      _ = _ := by ring
  have he : |err F (i,j)| ≤ (extra F i+extra F j)/2 := by
    rw [err_apply,basis_orth hi,sub_zero]
    linarith only [off_diag hN hF hi]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ |x i| * |x j|)).trans
    (le_of_eq (by ring))

theorem equation_B4 (hN : ExactGrid N) (hF : LargeImage N F) (x : Space) :
    dev F x ≤ (∑ i, |x i|) * ∑ i, extra F i * |x i| := by
  rw [← moment_error,tensor_inner]
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    weighted_entry hN hF x i j) ?_
  simp only [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  exact le_of_eq (by ring)

end
end Leech24.Frame
