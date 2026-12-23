import Leech24.Geometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev

/-!
# A weighted trace inequality for Euclidean frames

This proof uses an orthonormal basis of the ambient space, so there
is no exceptional case when the Gram matrix has deficient rank. The
weights in the trace inequality itself can even be negative.
-/
namespace Leech24
noncomputable section
open Module
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {I J : Type*} [Fintype I] [Fintype J]

theorem inner_sq_le (x y : V) : ⟪x, y⟫ ^ 2 ≤ q x * q y := by
  simpa only [sq, real_inner_self_eq_norm_sq, q] using real_inner_mul_inner_self_le x y

omit [Fintype I] in
theorem q_sum (s : Finset I) (v : I → V) (a : I → ℝ) :
    q (∑ i ∈ s, a i • v i) = ∑ i ∈ s, ∑ j ∈ s, a i * a j * ⟪v i, v j⟫ := by
  rw [q, ← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

def moment (v : I → V) (c : I → ℝ) (x : V) : V := ∑ i, (c i * ⟪v i, x⟫) • v i

theorem moment_trace (v : I → V) (c : I → ℝ) (b : OrthonormalBasis J ℝ V) :
    ∑ k, ⟪b k, moment v c (b k)⟫ = ∑ i, c i * q (v i) := by
  unfold moment
  simp_rw [inner_sum, real_inner_smul_right, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
  rfl

theorem moment_square (v : I → V) (c : I → ℝ) (b : OrthonormalBasis J ℝ V) :
    ∑ k, q (moment v c (b k)) = ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫ ^ 2 := by
  unfold moment
  simp_rw [q_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = (c i * c j * ⟪v i, v j⟫) * ∑ k, ⟪v i, b k⟫ * ⟪b k, v j⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_comm (v j) (b k)]
      ring
    _ = _ := by rw [b.sum_inner_mul_inner]; ring

theorem weighted_rank [FiniteDimensional ℝ V] (v : I → V) (c : I → ℝ) :
    (∑ i, c i * q (v i)) ^ 2 ≤
      (finrank ℝ V : ℝ) * ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫ ^ 2 := by
  let b := stdOrthonormalBasis ℝ V
  rw [← moment_trace v c b, ← moment_square v c b]
  have hh := sq_sum_le_card_mul_sum_sq
    (s := Finset.univ) (f := fun k => ⟪b k, moment v c (b k)⟫)
  rw [Finset.card_univ, Fintype.card_fin] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _))
  intro k _
  have hb : q (b k) = 1 := by simp [q]
  simpa only [hb, one_mul] using inner_sq_le (b k) (moment v c (b k))

/-- The trace upper bound for a finite set of distinct lines. -/
theorem trace_upper (v : I → V) (c b : I → ℝ)
    (hd : ∀ i, c i * q (v i) = b i)
    (ho : ∀ i j, i ≠ j → c i * c j * ⟪v i, v j⟫ ^ 2 ≤
      b i * b j - (b i + b j) / 2) :
    ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫ ^ 2 ≤
      (∑ i, b i) + (∑ i, b i) * ((∑ i, b i) - Fintype.card I) := by
  classical
  have h (i j : I) :
      c i * c j * ⟪v i, v j⟫ ^ 2 ≤
        (if j = i then b i else 0) + b i * b j - (b i + b j) / 2 := by
    by_cases hi : j = i
    · subst j
      rw [if_pos rfl, real_inner_self_eq_norm_sq, ← hd, q]
      exact le_of_eq (by ring)
    · simpa only [if_neg hi, zero_add] using ho i j (Ne.symm hi)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans ?_
  apply le_of_eq
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
  ring

theorem trace_bound_24 [FiniteDimensional ℝ V] (h24 : finrank ℝ V = 24)
    (v : I → V) (c b : I → ℝ) (hb : ∀ i, 0 < b i) (hd : ∀ i, c i * q (v i) = b i)
    (ho : ∀ i j, i ≠ j → c i * c j * ⟪v i, v j⟫ ^ 2 ≤
      b i * b j - (b i + b j) / 2) :
    ∑ i, (24 - 23 * b i) ≤ 24 := by
  rcases isEmpty_or_nonempty I with he | hn
  · simp
  have hs : 0 < ∑ i, b i := Finset.sum_pos (fun _ _ => hb _) Finset.univ_nonempty
  have hl := weighted_rank v c
  rw [h24, Nat.cast_ofNat] at hl
  simp_rw [hd] at hl
  have ht := hl.trans (mul_le_mul_of_nonneg_left (trace_upper v c b hd ho) (by norm_num))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  apply le_of_mul_le_mul_left _ hs
  linarith

end
end Leech24
