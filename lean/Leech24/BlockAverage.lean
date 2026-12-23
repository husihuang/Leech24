import Leech24.ExteriorExchange

/-!
# Selecting a representative with small contribution from the support
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def maxCopies (k : ℕ) := if k < 16 then k else if k=16 then 4 else if k=18 then 3 else 2

variable {N : Submodule ℤ Space} {w : Word}

theorem BlockWord.copies_bound (h : BlockWord N w) (i : Ax) :
    shortMult N w i ≤ maxCopies (supp w).card := by
  have hh := h.size_lower
  by_cases hm : (supp w).card < 16
  · rw [maxCopies,if_pos hm]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hs : (supp w).card = 16 ∨ (supp w).card = 18 ∨
      (supp w).card = 20 ∨ (supp w).card = 22 := by
    have := h.sizes; omega
  rcases hs with he|he|he|he
  · rw [he,show maxCopies 16 = 4 by decide]
    rw [he] at hh
    have ht := h.bound_sixteen he i
    have hl : 8 ≤ shortSize N w := by omega
    by_contra! hv
    have hu := Nat.mul_le_mul (show 5 ≤ shortMult N w i by omega) hl
    omega
  · rw [he,show maxCopies 18 = 3 by decide]
    rw [he] at hh
    exact h.bound_eighteen he (by omega) _
  · rw [he,show maxCopies 20 = 2 by decide]
    rw [he] at hh
    exact h.bound_large (Or.inl ⟨he,by omega⟩) _
  · rw [he,show maxCopies 22 = 2 by decide]
    rw [he] at hh
    exact h.bound_large (Or.inr ⟨he,by omega⟩) _

theorem exists_le_of_total {X : Type*} [Fintype X] [Nonempty X] {f : X → ℝ} {a : ℝ}
    (h : ∑ x, f x ≤ Nat.card X * a) : ∃ x, f x ≤ a := by
  by_contra! hn
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hn x)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card] at hh
  exact hh.not_ge h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : Space →ₗ[ℝ] V} {a : Word}

theorem BlockWord.small_stripe (hw : BlockWord N w) (hF : LargeImage N F)
    (ha : ModIn N (basePoint w a)) :
    ∃ d, ModIn N (basePoint w d) ∧ exterior w d = exterior w a ∧
      q (F (stripe (supp w) d)) ≤ (supp w).card + maxCopies (supp w).card * cost F (supp w) := by
  obtain ⟨c,hc⟩ := exists_le_of_total (stripe_average hw.exact_grid hF (block N w)
    (supp w) a (b := maxCopies (supp w).card) (fun i _ => hw.copies_bound i))
  obtain ⟨hc₁,hc₂⟩ := mem_short.mp c.property
  exact ⟨a+c.val,base_add ha hc₁,exterior_same _ hc₂,hc⟩

theorem multiple_necessary (hw : BlockWord N w) (hF : LargeImage N F) (hb : budget F < 0.745)
    (ha : ModIn N (basePoint w a)) (hm : 2 ≤ (exterior w a).card) :
    32 ≤ ((supp w).card:ℝ) + 4*(exterior w a).card +
      max (maxCopies (supp w).card : ℝ) (exteriorCost (exterior w a).card) * 0.745 := by
  obtain ⟨d,hd,he,ht⟩ := hw.small_stripe hF ha
  have hu := exterior_deficit hw hF hd (by rwa [he]) hb
    (le_max_right (maxCopies (supp w).card : ℝ) _)
  rw [he] at hu
  have hv := mul_le_mul_of_nonneg_right (le_max_left (maxCopies (supp w).card:ℝ)
    (exteriorCost (exterior w a).card)) (cost_nonneg F (supp w))
  linarith

end
end Leech24.Frame
