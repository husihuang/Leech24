import Leech24.ShortMoments

/-!
# A fourth moment certificate for a support of size twenty-two
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def localPolynomial (s : Finset Ax) (c : Word) :=
  (blockSum s c ^ 2 - 4) * (blockSum s c ^ 2 - 36)

theorem local_identity {s : Finset Ax} (hs : s.card = 22) (c : Word) :
    localPolynomial s c =
      24 * blockK s 4 c + 84 * blockSum s c ^ 2 - 1176 := by
  have he := moment₄ s c
  rw [hs] at he
  push_cast at he
  unfold localPolynomial
  linarith

theorem local_sum (C : BCode) {s : Finset Ax} (hs : s.card = 22) :
    (84 * (pairCount C s:ℝ) - 1176) * Nat.card C ≤ ∑ c : C, localPolynomial s c.val := by
  have hh : 0 ≤ ∑ c : C, blockK s 4 c.val :=
    (abs_nonneg _).trans (blockK_shift C s 4 0)
  simp only [local_identity hs,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    pair_total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  linarith

variable {N : Submodule ℤ Space} {w : Word}

theorem BlockWord.fourth_zero (h : BlockWord N w) (hk : (supp w).card = 22)
    (x : block N w) (hz : x ≠ 0) (ho : x ≠ h.full) :
    localPolynomial (supp w) x.val = 0 := by
  have ⟨hl,hu⟩ := h.short_gap x hz ho
  have he := h.exact_grid.even_wt (mem_short.mp x.property).1
  have ht : wt x.val = 8 ∨ wt x.val = 10 ∨ wt x.val = 12 ∨ wt x.val = 14 := by omega
  rw [localPolynomial,blockSum_eq (mem_short.mp x.property).2,hk]
  rcases ht with h|h|h|h <;> norm_num [h]

theorem BlockWord.fourth_bound (h : BlockWord N w) (hk : (supp w).card = 22) :
    (84 * (shortPairs N w:ℝ) - 1176) * shortSize N w ≤ 430080 := by
  refine (local_sum (block N w) hk).trans ?_
  have hh := sum_two_exceptions (fun x : block N w => localPolynomial (supp w) x.val)
    0 h.full (p := 0) (q := 215040) (by norm_num)
    (by change localPolynomial (supp w) 0 ≤ _
        rw [localPolynomial,zero_score,hk]; norm_num)
    (by change localPolynomial (supp w) w ≤ _
        rw [localPolynomial,full_score,hk]; norm_num)
    (fun x hx hy => (h.fourth_zero hk x hx hy).le)
  linarith

end
end Leech24.Frame
