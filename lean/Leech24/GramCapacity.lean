import Leech24.FrobeniusBounds

/-!
# Bounding the size of a family from two inner-product bounds
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : Space →ₗ[ℝ] V} {X : Type*}

theorem gram_row (s : Finset X) (x : X → Space) {M D : ℝ}
    (hd : ∀ i ∈ s, q (x i)^2 ≤ D)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i,x j⟫^2 ≤ M)
    (i : X) (hi : i ∈ s) :
    ∑ j ∈ s, ⟪x i,x j⟫^2 ≤ s.card*M+(D-M) := by
  have h (j) (hj : j ∈ s) :
      ⟪x i,x j⟫^2 ≤ M + if j=i then D-M else 0 := by
    split
    next he =>
      rw [he,real_inner_self_eq_norm_sq,add_sub_cancel]
      exact hd i hi
    next he => simpa using ho i hi j hj (Ne.symm he)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq',if_pos hi]

theorem gram_cap (s : Finset X) (x : X → Space) {M D u : ℝ}
    (hd : ∀ i ∈ s, q (x i)^2 ≤ D)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i,x j⟫^2 ≤ M)
    (hf : frobSq F ≤ (3/4)^2) (hl : ∀ i ∈ s, u ≤ dev F (x i)) (hp : 0 ≤ u)
    (hs : s.Nonempty) :
    s.card * (u^2-(3/4)^2*M) ≤ (3/4)^2*(D-M) := by
  have ha := Finset.sum_le_sum hl
  rw [Finset.sum_const,nsmul_eq_mul] at ha
  have hu := Finset.sum_le_sum (s := s) (gram_row s x hd ho)
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  have h := (pow_le_pow_left₀ (by positivity) ha 2).trans
    ((frobenius_bound F s x).trans (mul_le_mul hf hu
      (by exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _)))
  have hn : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  apply le_of_mul_le_mul_left _ hn
  linarith

end
end Leech24.Frame
