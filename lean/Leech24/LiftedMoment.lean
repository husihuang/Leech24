import Leech24.GreenDual

/-!
# The entrywise squared Gram matrix and the exact norm of a weighted moment
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


variable {m : Fin r → Fin n → ℕ}

def vec (H : Hole Standard.Λ (Fin r) (Fin n)) (p : Fin r → Fin n → ℝ) :=
  ∑ a, ∑ i, p a i • H.y a i

def mat (H : Hole Standard.Λ (Fin r) (Fin n)) (p : Fin r → Fin n → ℝ) :=
  ∑ a, ∑ i, p a i • momentVec (H.y a i)

omit [NeZero n] [NeZero r] in
theorem pair_vec (H : Hole Standard.Λ (Fin r) (Fin n)) (p : Fin r → Fin n → ℝ)
    (x : Space) :
    ⟪vec H p,x⟫ = ∑ a, ∑ i, p a i * ⟪H.y a i,x⟫ := by
  simp only [vec,sum_inner,real_inner_smul_left]

omit [NeZero n] [NeZero r] in
theorem pair_mat (H : Hole Standard.Λ (Fin r) (Fin n)) (p : Fin r → Fin n → ℝ)
    (x : Tensor) :
    ⟪mat H p,x⟫ = ∑ a, ∑ i, p a i * ⟪momentVec (H.y a i),x⟫ := by
  simp only [mat,sum_inner,real_inner_smul_left]

theorem Family.entry (h : Family r n) (hg : IsGram H.y) (a b : Fin r) (i j : Fin n) :
    ⟪H.y a i,H.y b j⟫^2 = (if b=a ∧ j=i then 6 else 0) - ⟪H.y a i,H.y b j⟫ := by
  rw [hg,gram]
  by_cases he : b=a
  · simp [he,h.edge_sq]
  simp [he]

theorem Family.site_mat (h : Family r n) (hg : IsGram H.y) (p : Fin r → Fin n → ℝ)
    (a : Fin r) (i : Fin n) :
    ⟪momentVec (H.y a i),mat H p⟫ = 6 * p a i - ⟪H.y a i,vec H p⟫ := by
  simp only [mat,inner_sum,real_inner_smul_right,tensor_sq,h.entry hg,mul_sub,
    sum_sub_distrib,vec]
  congr 1
  rw [sum_eq_single a]
  · simp [mul_ite,mul_comm]
  · intro b _ hba; simp [hba]
  simp

theorem Family.mat_pair (h : Family r n) (hg : IsGram H.y) (p c : Fin r → Fin n → ℝ) :
    ⟪mat H p,mat H c⟫ = 6 * (∑ a, ∑ i, p a i * c a i) - ⟪vec H p,vec H c⟫ := by
  rw [pair_mat,pair_vec,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [h.site_mat hg]; ring

omit [NeZero n] [NeZero r] in
theorem mat_trace (H : Hole Standard.Λ (Fin r) (Fin n)) (p : Fin r → Fin n → ℝ) :
    ⟪mat H p,identTensor⟫ = 2 * ∑ a, ∑ i, p a i := by
  simp only [pair_mat,Frame.moment_trace,H.radius,mul_sum,mul_comm _ (2:ℝ)]

end
end Leech24.ExteriorBounds
