import Leech24.ComparisonKernel
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The minimum cost of changing exactly k coordinates
-/
namespace Leech24.Comparison
noncomputable section
open Finset
open scoped Classical
variable {f : Fin 24 → ℕ} {b k : ℕ} {S : Finset (Fin 24)}

def low (f : Fin 24 → ℕ) (i : ℕ) := (univ.filter fun j => f j ≤ i).card

def best (f : Fin 24 → ℕ) (b k : ℕ) := ∑ i ∈ range b, (k - low f i)

def Greedy (f : Fin 24 → ℕ) (S : Finset (Fin 24)) :=
  ∀ i ∈ S, ∀ j ∉ S, f i ≤ f j

theorem greedy_exists (f : Fin 24 → ℕ) (hk : k ≤ 24) :
    ∃ S : Finset (Fin 24), S.card = k ∧ Greedy f S := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp [Greedy]⟩
  | succ k ih =>
    obtain ⟨S,hS,hs⟩ := ih (by omega)
    have hn : (univ \ S).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset (subset_univ _),card_univ,hS]
      simp only [Fintype.card_fin]
      omega
    obtain ⟨i,hi,hm⟩ := exists_min_image _ f hn
    have hi' := (mem_sdiff.mp hi).2
    refine ⟨insert i S,by rw [card_insert_of_notMem hi',hS],?_⟩
    intro x hx j hj
    simp only [mem_insert,not_or] at hx hj
    rcases hx with rfl|hx
    · exact hm j (mem_sdiff.mpr ⟨mem_univ _,hj.2⟩)
    exact hs x hx j hj.2

theorem layers (hf : ∀ i, f i ≤ b) (S : Finset (Fin 24)) :
    ∑ i ∈ S, f i = ∑ j ∈ range b, (S.filter fun i => j < f i).card := by
  have hh (i : Fin 24) : f i = ∑ j ∈ range b, if j < f i then 1 else (0:ℕ) := by
    have he : (range b).filter (fun j => j < f i) = range (f i) := by
      ext j
      simp only [mem_filter,mem_range]
      have := hf i
      omega
    simp [he]
  conv_lhs => arg 2; ext i; rw [hh i]
  rw [sum_comm]
  simp

theorem cut_card (f : Fin 24 → ℕ) (S : Finset (Fin 24)) (j : ℕ) :
    (S.filter fun i => f i ≤ j).card + (S.filter fun i => j < f i).card = S.card := by
  rw [← card_union_of_disjoint (by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_filter.mp hj).2.not_ge (mem_filter.mp hi).2)]
  congr 1
  ext i
  simp only [mem_union,mem_filter,← and_or_left]
  simp [le_or_gt]

theorem best_lower (hf : ∀ i, f i ≤ b) (hs : k ≤ S.card) :
    best f b k ≤ ∑ i ∈ S, f i := by
  rw [layers hf,best]
  apply sum_le_sum
  intro j _
  have hl : (S.filter fun i => f i ≤ j).card ≤ low f j :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  have hh := cut_card f S j
  omega

theorem best_greedy (hf : ∀ i, f i ≤ b) (hs : Greedy f S) :
    best f b S.card = ∑ i ∈ S, f i := by
  refine (best_lower hf le_rfl).antisymm ?_
  rw [layers hf,best]
  apply sum_le_sum
  intro j _
  by_cases hh : (S.filter fun i => j < f i).Nonempty
  · obtain ⟨i,hi⟩ := hh
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    have he : (univ.filter fun i => f i ≤ j) = (S.filter fun i => f i ≤ j) := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      refine ⟨fun hx => ⟨?_,hx⟩,And.right⟩
      by_contra hx'
      exact ht.not_ge ((hs i hi x hx').trans hx)
    rw [low,he]
    have := cut_card f S j
    omega
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty]
  exact Nat.zero_le _

theorem best_attained (hf : ∀ i, f i ≤ b) (hk : k ≤ 24) :
    ∃ S : Finset (Fin 24), S.card = k ∧ (∑ i ∈ S, f i) = best f b k := by
  obtain ⟨S,he,hs⟩ := greedy_exists f hk
  exact ⟨S,he,he ▸ (best_greedy hf hs).symm⟩

theorem best_one (hf : ∀ i, f i ≤ b) : ∃ i, f i = best f b 1 := by
  obtain ⟨S,hS,he⟩ := best_attained hf (by decide : 1 ≤ 24)
  obtain ⟨i,rfl⟩ := card_eq_one.mp hS
  exact ⟨i,by simpa only [sum_singleton] using he⟩

theorem best_le (hf : ∀ i, f i ≤ b) (i : Fin 24) : best f b 1 ≤ f i := by
  simpa only [sum_singleton] using best_lower hf (S := {i}) (k := 1) (by simp)

end
end Leech24.Comparison
