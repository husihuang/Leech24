import Leech24.RepeatedColumns

/-!
# Bounds with only the zero and full words as exceptions
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



theorem sum_two_exceptions {X : Type*} [Fintype X] (f : X → ℝ)
    (a b : X) {p q : ℝ} (hp : p ≤ q) (ha : f a ≤ q) (hb : f b ≤ q)
    (h : ∀ x, x ≠ a → x ≠ b → f x ≤ p) :
    ∑ x, f x ≤ (Nat.card X:ℝ) * p + 2 * (q-p) := by
  have ht (x) : f x ≤ p + (if x=a then q-p else 0) + (if x=b then q-p else 0) := by
    split
    next he => rw [he]; split <;> linarith
    next he =>
      split
      next he' => rw [he']; linarith
      next he' => simpa using h x he he'
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => ht x)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _),if_pos (Finset.mem_univ _),Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Nat.card_eq_fintype_card]
  linarith

abbrev shortSize (N : Submodule ℤ Space) (w : Word) := Nat.card (block N w)
abbrev shortPairs (N : Submodule ℤ Space) (w : Word) := pairCount (block N w) (supp w)
abbrev shortMult (N : Submodule ℤ Space) (w : Word) := multiplicity (block N w) (supp w)

variable {N : Submodule ℤ Space} {w : Word}

theorem zero_score (s : Finset Ax) : blockSum s 0 = s.card := by
  simp [blockSum,spin]

theorem full_score (w : Word) : blockSum (supp w) w = -((supp w).card : ℝ) := by
  rw [blockSum_eq (Finset.Subset.refl _),wt_card,Int.cast_natCast]; ring

theorem BlockWord.inner_score (h : BlockWord N w) (x : block N w)
    (hz : x ≠ 0) (ho : x ≠ h.full) :
    |blockSum (supp w) x.val| ≤ (supp w).card - (16:ℝ) := by
  obtain ⟨h₀,h₁⟩ := h.short_gap x hz ho
  have hl : (8:ℝ) ≤ wt x.val := by exact_mod_cast h₀
  have hu : (wt x.val:ℝ) ≤ (supp w).card - (8:ℝ) := by exact_mod_cast h₁
  rw [blockSum_eq (mem_short.mp x.property).2,abs_le]
  constructor <;> linarith

theorem BlockWord.square_bound (h : BlockWord N w) (hk : 16 ≤ (supp w).card) :
    (shortPairs N w:ℝ) * shortSize N w ≤ (shortSize N w:ℝ)*((supp w).card - (16:ℝ))^2 +
    2 * (((supp w).card:ℝ)^2 - ((supp w).card - (16:ℝ))^2) := by
  rw [shortPairs,shortSize,← pair_total]
  refine sum_two_exceptions _ 0 h.full ?_ ?_ ?_ ?_
  · have ht : (16:ℝ) ≤ (supp w).card := by exact_mod_cast hk
    nlinarith
  · rw [Submodule.coe_zero,zero_score]
  · change blockSum (supp w) w ^ 2 ≤ _
    rw [full_score,neg_sq]
  · intro x hz ho
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.inner_score x hz ho) _

theorem BlockWord.column_bound (h : BlockWord N w) (i : Ax) :
    (shortMult N w i:ℝ) * shortSize N w ≤
      (shortSize N w:ℝ)*((supp w).card-(16:ℝ)) + 32 := by
  have he (c : Word) : spin c i * blockSum (supp w) c ≤ |blockSum (supp w) c| := by
    rcases spin_cases c i with hi|hi
    · rw [hi,one_mul]; exact le_abs_self _
    · rw [hi,neg_one_mul]; exact neg_le_abs _
  have ht := sum_two_exceptions (fun x : block N w => |blockSum (supp w) x.val|) 0 h.full
    (p := (supp w).card-(16:ℝ)) (q := ((supp w).card:ℝ)) (by linarith)
    (by change |blockSum (supp w) 0| ≤ _
        rw [zero_score,abs_of_nonneg (Nat.cast_nonneg _)])
    (by change |blockSum (supp w) w| ≤ _
        rw [full_score,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)])
    h.inner_score
  rw [shortMult,shortSize,← column_total]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun x _ => he x.val)).trans
    (ht.trans (by linarith))

end
end Leech24.Frame
