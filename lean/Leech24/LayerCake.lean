import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite layer-cake lemma

Only positive superlevels are needed. The proof removes a whole
minimal level and so applies without any distinctness assumption.
-/
namespace Leech24
open scoped Classical

theorem layer_cake {X : Type*} (s : Finset X) (b f : X → ℝ)
    (hb : ∀ x ∈ s, 0 ≤ b x)
    (hf : ∀ d : ℝ, 0 < d → ∑ x ∈ s with d ≤ b x, f x ≤ 0) :
    ∑ x ∈ s, b x * f x ≤ 0 := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with h | hn
  · simp [h]
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image b hn
  let t := s.filter fun x => b a < b x
  have hts : t ⊆ s := Finset.filter_subset _ _
  have hlt : t ⊂ s := ⟨hts, fun h => (lt_irrefl _) (Finset.mem_filter.mp (h ha)).2⟩
  have hs : b a * ∑ x ∈ s, f x ≤ 0 := by
    rcases (hb _ ha).eq_or_lt with h | h
    · simp [← h]
    have he : s.filter (fun x => b a ≤ b x) = s := Finset.filter_true_of_mem hmin
    have hh := hf _ h
    rw [he] at hh
    exact mul_nonpos_of_nonneg_of_nonpos h.le hh
  have ht : ∑ x ∈ t, (b x - b a) * f x ≤ 0 := by
    refine ih t hlt (fun x => b x - b a) (fun x hx => sub_nonneg.mpr (hmin x (hts hx))) ?_
    intro d hd
    have he : t.filter (fun x => d ≤ b x - b a) = s.filter (fun x => d + b a ≤ b x) := by
      ext x
      simp only [t, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, _⟩, hh⟩
        exact ⟨hx, by linarith⟩
      · rintro ⟨hx, hh⟩
        exact ⟨⟨hx, by linarith⟩, by linarith⟩
    rw [he]
    exact hf _ (add_pos_of_pos_of_nonneg hd (hb _ ha))
  have he : ∑ x ∈ t, (b x - b a) * f x = ∑ x ∈ s, (b x - b a) * f x := by
    refine Finset.sum_subset hts ?_
    intro x hx hxt
    have hh := (hmin x hx).antisymm (le_of_not_gt fun h => hxt (Finset.mem_filter.mpr ⟨hx, h⟩))
    rw [hh, sub_self, zero_mul]
  rw [he] at ht
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
  linarith

end Leech24
