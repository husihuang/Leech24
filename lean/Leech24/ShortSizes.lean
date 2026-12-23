import Leech24.ShortFourth

/-!
# Numerical bounds on the shortened code and its repeated columns
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {w : Word}

/-- Bounds before rounding the cardinality to a power of two. -/
def maxShort (k : ℕ) : ℕ :=
  if k = 16 then 32 else if k = 18 then 45 else if k = 20 then 192 else
    if k = 22 then 640 else 2

theorem BlockWord.size_upper (h : BlockWord N w) :
    shortSize N w ≤ maxShort (supp w).card := by
  by_cases hk : (supp w).card < 16
  · rw [shortSize,h.short_small hk]
    unfold maxShort
    split_ifs <;> decide
  have hh := h.square_bound (by omega)
  have hp : ((supp w).card:ℝ) ≤ shortPairs N w := by
    exact_mod_cast count_lower (block N w) (supp w)
  have he := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (shortSize N w))
  have hs : (supp w).card = 16 ∨ (supp w).card = 18 ∨
      (supp w).card = 20 ∨ (supp w).card = 22 := by
    have := h.sizes
    omega
  by_contra! hn
  have hl : ((maxShort (supp w).card:ℝ)+1) ≤ shortSize N w := by
    exact_mod_cast (show maxShort (supp w).card+1 ≤ shortSize N w by omega)
  rcases hs with hs|hs|hs|hs
  · rw [hs] at hh he hl
    rw [show maxShort 16 = 32 by decide] at hl
    push_cast at hh he hl
    linarith
  · rw [hs] at hh he hl
    rw [show maxShort 18 = 45 by decide] at hl
    push_cast at hh he hl
    linarith
  · rw [hs] at hh he hl
    rw [show maxShort 20 = 192 by decide] at hl
    push_cast at hh he hl
    linarith
  · have ht := h.fourth_bound hs
    rw [hs] at he hl
    rw [show maxShort 22 = 640 by decide] at hl
    push_cast at he hl
    linarith

theorem BlockWord.bound_sixteen (h : BlockWord N w) (hk : (supp w).card = 16) (i : Ax) :
    shortMult N w i * shortSize N w ≤ 32 := by
  have hh := h.column_bound i
  rw [hk] at hh
  push_cast at hh
  have ht : (shortMult N w i:ℝ) * shortSize N w ≤ 32 := by linarith
  exact_mod_cast ht

theorem BlockWord.bound_eighteen (h : BlockWord N w) (hk : (supp w).card = 18)
    (hn : 32 ≤ shortSize N w) (i : Ax) : shortMult N w i ≤ 3 := by
  have hh := h.column_bound i
  rw [hk] at hh
  push_cast at hh
  by_contra! hv
  have hm : (4:ℝ) ≤ shortMult N w i := by exact_mod_cast (show 4 ≤ shortMult N w i by omega)
  have hh' : (32:ℝ) ≤ shortSize N w := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (shortSize N w))]

theorem BlockWord.bound_large (h : BlockWord N w)
    (hk : ((supp w).card = 20 ∧ 128 ≤ shortSize N w) ∨
      ((supp w).card = 22 ∧ 512 ≤ shortSize N w)) (i : Ax) : shortMult N w i ≤ 2 := by
  by_contra! hv
  have hh : (supp w).card + shortMult N w i^2 ≤ shortPairs N w + shortMult N w i :=
    mult_count _ _ _
  have hm : (supp w).card+6 ≤ shortPairs N w := by
    nlinarith [Nat.mul_le_mul (show 3 ≤ shortMult N w i by omega)
      (show 2 ≤ shortMult N w i - 1 by omega)]
  have ha : ((supp w).card:ℝ)+6 ≤ shortPairs N w := by exact_mod_cast hm
  have hp := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) (shortSize N w))
  rcases hk with ⟨hk,hn⟩|⟨hk,hn⟩
  · have ht := h.square_bound (by omega)
    have hr : (128:ℝ) ≤ shortSize N w := by exact_mod_cast hn
    rw [hk] at hp ht
    push_cast at hp ht
    linarith
  · have ht := h.fourth_bound hk
    have hr : (512:ℝ) ≤ shortSize N w := by exact_mod_cast hn
    rw [hk] at hp
    push_cast at hp
    linarith

end
end Leech24.Frame
