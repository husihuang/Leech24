import Leech24.Index
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Table 6 and the reduction to three orders

The four integers in the domain describe inclusive ranges. The second
variable is 1000 times the manuscript variable 8s (or 8s₊ in Appendix G).
The last two entries are in units of 1/100000. Each row is allowed its
own test function. The analytic estimates needed for those functions
are hypotheses of the reduction, and are kept separate.
-/

namespace Leech24.Table

structure Row where
  minJ : ℕ
  maxJ : ℕ
  left : ℕ
  right : ℕ
  lower : ℕ
  upper : ℕ
  deriving Repr, DecidableEq

def rows : List Row :=
  [⟨0, 8, 0, 80, 14193, 13600⟩,
   ⟨10, 12, 0, 30, 22320, 16302⟩,
   ⟨14, 16, 0, 30, 33366, 28747⟩,
   ⟨10, 12, 30, 45, 21835, 16796⟩,
   ⟨14, 16, 30, 45, 22765, 17866⟩,
   ⟨10, 12, 45, 58, 22700, 15791⟩,
   ⟨14, 16, 45, 58, 27487, 19415⟩,
   ⟨10, 12, 58, 80, 29086, 18058⟩,
   ⟨14, 16, 58, 80, 34512, 22243⟩,
   ⟨18, 18, 0, 11, 26729, 25680⟩,
   ⟨18, 18, 11, 19, 16310, 15634⟩,
   ⟨18, 18, 19, 30, 14747, 14184⟩,
   ⟨18, 18, 30, 42, 16452, 15202⟩,
   ⟨18, 18, 42, 56, 19032, 16379⟩,
   ⟨18, 18, 56, 80, 25200, 19921⟩]

def Covers (b : Row) (j : ℕ) (t : ℝ) : Prop :=
  b.minJ ≤ j ∧ j ≤ b.maxJ ∧ (b.left : ℝ) ≤ t ∧ t ≤ (b.right : ℝ)

theorem all_gaps : ∀ b ∈ rows, b.upper + 563 ≤ b.lower := by decide

theorem least_gap_attained : ∃ b ∈ rows, b.upper + 563 = b.lower := by
  exact ⟨⟨18, 18, 19, 30, 14747, 14184⟩, by decide, by decide⟩

theorem covers_every_parameter {j : ℕ} {t : ℝ} (he : j % 2 = 0) (hj : j ≤ 18)
    (hl : 0 ≤ t) (hu : t ≤ 80) : ∃ b ∈ rows, Covers b j t := by
  by_cases j0 : j ≤ 8
  · refine ⟨⟨0, 8, 0, 80, 14193, 13600⟩, by decide, ?_⟩
    simp only [Covers]
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
  by_cases j1 : j ≤ 12
  · by_cases x0 : t ≤ 30
    · refine ⟨⟨10, 12, 0, 30, 22320, 16302⟩, by decide, ?_⟩
      simp only [Covers]
      refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
    by_cases x1 : t ≤ 45
    · refine ⟨⟨10, 12, 30, 45, 21835, 16796⟩, by decide, ?_⟩
      simp only [Covers]
      refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
    by_cases x2 : t ≤ 58
    · refine ⟨⟨10, 12, 45, 58, 22700, 15791⟩, by decide, ?_⟩
      simp only [Covers]
      refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
    refine ⟨⟨10, 12, 58, 80, 29086, 18058⟩, by decide, ?_⟩
    simp only [Covers]
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
  by_cases j2 : j ≤ 16
  · by_cases x0 : t ≤ 30
    · refine ⟨⟨14, 16, 0, 30, 33366, 28747⟩, by decide, ?_⟩
      simp only [Covers]
      refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
    by_cases x1 : t ≤ 45
    · refine ⟨⟨14, 16, 30, 45, 22765, 17866⟩, by decide, ?_⟩
      simp only [Covers]
      refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
    by_cases x2 : t ≤ 58
    · refine ⟨⟨14, 16, 45, 58, 27487, 19415⟩, by decide, ?_⟩
      simp only [Covers]
      refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
    refine ⟨⟨14, 16, 58, 80, 34512, 22243⟩, by decide, ?_⟩
    simp only [Covers]
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
  by_cases x0 : t ≤ 11
  · refine ⟨⟨18, 18, 0, 11, 26729, 25680⟩, by decide, ?_⟩
    simp only [Covers]
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
  by_cases x1 : t ≤ 19
  · refine ⟨⟨18, 18, 11, 19, 16310, 15634⟩, by decide, ?_⟩
    simp only [Covers]
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
  by_cases x2 : t ≤ 30
  · refine ⟨⟨18, 18, 19, 30, 14747, 14184⟩, by decide, ?_⟩
    simp only [Covers]
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
  by_cases x3 : t ≤ 42
  · refine ⟨⟨18, 18, 30, 42, 16452, 15202⟩, by decide, ?_⟩
    simp only [Covers]
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
  by_cases x4 : t ≤ 56
  · refine ⟨⟨18, 18, 42, 56, 19032, 16379⟩, by decide, ?_⟩
    simp only [Covers]
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
  refine ⟨⟨18, 18, 56, 80, 25200, 19921⟩, by decide, ?_⟩
  simp only [Covers]
  refine ⟨by omega, by omega, ?_, ?_⟩ <;> norm_num <;> linarith

/-- The uniform loss of 0.002 in G.5 leaves a strictly positive gap. -/
theorem gap_after_loss {b : Row} (hb : b ∈ rows) {loss : ℝ}
    (hloss : loss ≤ 2 / 1000) :
    (363 : ℝ) / 100000 ≤ (b.lower : ℝ) / 100000 - loss - b.upper / 100000 := by
  have ht : (b.upper : ℝ) + 563 ≤ b.lower := by
    exact_mod_cast all_gaps b hb
  linarith

/-- The scalar argument of Proposition 6.1, including closed endpoints.
The missing analytic inputs must concern the very same function on each row. -/
theorem exclude {j : ℕ} {t loss : ℝ} (he : j % 2 = 0) (hl : 0 ≤ t)
    (hu : t ≤ 80) (hbudget : loss ≤ 2 / 1000) (S : Row → ℝ)
    (lower : ∀ b ∈ rows, Covers b j t → b.lower / (100000 : ℝ) - loss ≤ S b)
    (upper : ∀ b ∈ rows, Covers b j t → S b ≤ b.upper / (100000 : ℝ)) :
    20 ≤ j := by
  by_contra h
  obtain ⟨b, hb, hbj⟩ := covers_every_parameter he (by omega) hl hu
  linarith [lower b hb hbj, upper b hb hbj, gap_after_loss hb hbudget]

theorem quotient {n d ℓ : ℕ} {t loss : ℝ}
    (hn : 6144 < n) (hn' : n < 10240) (hd : 2 ^ d ∣ n)
    (hr : ℓ ≤ d) (he : (d - ℓ) % 2 = 0)
    (hl : 0 ≤ t) (hu : t ≤ 80) (hbudget : loss ≤ 2 / 1000) (S : Row → ℝ)
    (lower : ∀ b ∈ rows, Covers b (d + ℓ) t → b.lower / (100000 : ℝ) - loss ≤ S b)
    (upper : ∀ b ∈ rows, Covers b (d + ℓ) t → S b ≤ b.upper / (100000 : ℝ))
    (no3 : d = 10 → ℓ = d → ¬ 3 ∣ n)
    (no7 : d = 10 → ℓ = d → ¬ 7 ∣ n) : n = 8192 := by
  exact quotient_order hn hn' hd hr
    (exclude (index_even d ℓ hr he) hl hu hbudget S lower upper) no3 no7

end Leech24.Table
