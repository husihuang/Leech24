import Leech24.SparseAverage

/-!
# Entry and row estimates from the minimum and Frobenius norm
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {i j : Ax} {s t : Finset Ax}

def extra (F : Space →ₗ[ℝ] V) (i : Ax) := max (devDiag F i) 0
def cost (F : Space →ₗ[ℝ] V) (s : Finset Ax) := ∑ i ∈ s, extra F i

theorem extra_nonneg (F : Space →ₗ[ℝ] V) (i : Ax) : 0 ≤ extra F i := le_max_right _ _
theorem cost_nonneg (F : Space →ₗ[ℝ] V) (s : Finset Ax) : 0 ≤ cost F s :=
  Finset.sum_nonneg fun _ _ => extra_nonneg _ _
theorem cost_le (F : Space →ₗ[ℝ] V) (s : Finset Ax) : cost F s ≤ budget F :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => extra_nonneg _ _)
theorem cost_add (F : Space →ₗ[ℝ] V) (hd : Disjoint s t) :
    cost F s + cost F t = cost F (s ∪ t) := (Finset.sum_union hd).symm
theorem diag_le (F : Space →ₗ[ℝ] V) (i : Ax) : q (F (basisVec i)) ≤ 1 + extra F i := by
  have ht : devDiag F i ≤ extra F i := le_max_left _ _
  unfold devDiag at ht; linarith

theorem sum_diag (F : Space →ₗ[ℝ] V) (s : Finset Ax) :
    ∑ i ∈ s, q (F (basisVec i)) ≤ s.card + cost F s := by
  have ht := Finset.sum_le_sum (s := s) (fun i _ => diag_le F i)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht

theorem err_apply (F : Space →ₗ[ℝ] V) (i j : Ax) :
    err F (i,j) = ⟪F (basisVec i),F (basisVec j)⟫ - ⟪basisVec i,basisVec j⟫ := rfl

theorem err_symm (F : Space →ₗ[ℝ] V) (i j : Ax) : err F (i,j) = err F (j,i) := by
  rw [err_apply,err_apply,real_inner_comm (F _),real_inner_comm (basisVec i)]

theorem off_diag (hN : ExactGrid N) (hF : LargeImage N F) (hn : i ≠ j) :
    2*|⟪F (basisVec i),F (basisVec j)⟫| ≤ extra F i + extra F j := by
  have ha : basisVec i+basisVec j ∈ N := by
    rw [basisVec,basisVec,← map_add,hN,map_add,tot_unitZ,tot_unitZ]; decide
  have hs : basisVec i-basisVec j ∈ N := by
    rw [basisVec,basisVec,← map_sub,hN,map_sub,tot_unitZ,tot_unitZ]; decide
  have ht := hF _ ha (by
    intro h
    have he := q_add (basisVec i) (basisVec j)
    rw [h,q_zero,basis_norm,basis_norm,basis_orth hn] at he
    norm_num at he)
  have hu := hF _ hs (by
    intro h
    have he := q_sub (basisVec i) (basisVec j)
    rw [h,q_zero,basis_norm,basis_norm,basis_orth hn] at he
    norm_num at he)
  rw [map_add,q_add] at ht
  rw [map_sub,q_sub] at hu
  rcases le_total 0 ⟪F (basisVec i),F (basisVec j)⟫ with h|h
  · rw [abs_of_nonneg h]; linarith [diag_le F i,diag_le F j]
  · rw [abs_of_nonpos h]; linarith [diag_le F i,diag_le F j]

theorem signed_entry (hN : ExactGrid N) (hF : LargeImage N F) (a : Word) (i j : Ax) :
    spin a i * spin a j * err F (i,j) ≤ (extra F i + extra F j)/2 := by
  rw [err_apply]
  by_cases he : i=j
  · subst j
    rw [spin_sq,one_mul,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    change q _ - q _ ≤ _
    rw [basis_norm]; linarith [diag_le F i]
  rw [basis_orth he,sub_zero]
  have ht := off_diag hN hF he
  have hu := le_abs_self (spin a i * spin a j * ⟪F (basisVec i),F (basisVec j)⟫)
  have hs (k) : |spin a k| = 1 := by rcases spin_cases a k with h|h <;> simp [h]
  rw [abs_mul,abs_mul,hs,hs,one_mul,one_mul] at hu
  linarith

end
end Leech24.Frame
