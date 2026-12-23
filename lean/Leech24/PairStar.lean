import Leech24.PairParity

/-!
# Rigidity of families of intersecting two-element sets
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {s T : Finset Ax} {P : Ax → Finset Ax} {b : Ax}

def through (s : Finset Ax) (P : Ax → Finset Ax) (a : Ax) := s.filter (fun i => a ∈ P i)

structure Clique (s : Finset Ax) (P : Ax → Finset Ax) (T : Finset Ax) : Prop where
  big : 4 ≤ s.card
  two : ∀ i ∈ s, (P i).card = 2
  sub : ∀ i ∈ s, P i ⊆ T
  common : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (P i ∩ P j).card = 1

namespace Clique
variable (h : Clique s P T)
include h

theorem meets {i j : Ax} (hi : i ∈ s) (hj : j ∈ s) : ∃ a ∈ P i, a ∈ P j := by
  have ht : (P i ∩ P j).Nonempty := by
    apply Finset.card_pos.mp
    by_cases hh : i=j
    · rw [hh,Finset.inter_self,h.two _ hj]; decide
    rw [h.common _ hi _ hj hh]; decide
  obtain ⟨a,ha⟩ := ht
  exact ⟨a,Finset.mem_inter.mp ha⟩

theorem large_star : ∃ b ∈ T, 3 ≤ (through s P b).card := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ((show 0 < 4 by decide).trans_le h.big)
  obtain ⟨b,c,_,he⟩ := Finset.card_eq_two.mp (h.two _ hi)
  have hb : b ∈ P i := by simp [he]
  have hc : c ∈ P i := by simp [he]
  have hu : through s P b ∪ through s P c = s := by
    refine Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) ?_
    intro j hj
    obtain ⟨k,hk,hk'⟩ := h.meets hi hj
    rw [he,Finset.mem_insert,Finset.mem_singleton] at hk
    simp only [through,Finset.mem_union,Finset.mem_filter]
    rcases hk with rfl|rfl <;> tauto
  have heq := Finset.card_union_add_card_inter (through s P b) (through s P c)
  rw [hu] at heq
  have h₁ : 0 < (through s P b ∩ through s P c).card := Finset.card_pos.mpr
    ⟨i,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hi,hb⟩,Finset.mem_filter.mpr ⟨hi,hc⟩⟩⟩
  by_cases h₂ : 3 ≤ (through s P b).card
  · exact ⟨b,h.sub _ hi hb,h₂⟩
  have := h.big
  exact ⟨c,h.sub _ hi hc,by omega⟩

theorem center : ∃ b ∈ T, ∀ i ∈ s, b ∈ P i := by
  obtain ⟨b,hb,ht⟩ := h.large_star
  refine ⟨b,hb,fun i hi => ?_⟩
  by_contra hn
  choose! f hf hg using fun j (hj : j ∈ through s P b) =>
    h.meets (Finset.mem_filter.mp hj).1 hi
  have hl : (through s P b).card ≤ (P i).card := by
    refine Finset.card_le_card_of_injOn f (fun j hj => hg j hj) ?_
    intro j hj k hk he
    by_contra hne
    have hm : (P j ∩ P k).card = 1 := h.common _ (Finset.mem_filter.mp hj).1 _
      (Finset.mem_filter.mp hk).1 hne
    have hu : ({b,f j}:Finset Ax) ⊆ P j ∩ P k := by
      refine Finset.insert_subset (Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hj).2,(Finset.mem_filter.mp hk).2⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hf j hj,by rw [he]; exact hf k hk⟩))
    have hz : b ≠ f j := fun hh => hn (hh.symm ▸ hg j hj)
    have hh := Finset.card_le_card hu
    rw [Finset.card_pair hz,hm] at hh
    contradiction
  rw [h.two _ hi] at hl
  omega

theorem realize (he : T.card = s.card+1) :
    ∃ a ∈ T, ∃ f : Ax → Ax, Set.BijOn f (↑s) (↑(T.erase a)) ∧
      ∀ i ∈ s, P i = {a,f i} := by
  obtain ⟨a,ha,hh⟩ := h.center
  have h₁ (i) (hi : i ∈ s) : ∃ b, (P i).erase a = {b} := by
    rw [← Finset.card_eq_one,Finset.card_erase_of_mem (hh _ hi),h.two _ hi]
  choose! f hf using h₁
  have hg (i) (hi : i ∈ s) : P i = {a,f i} := by
    rw [← hf i hi,Finset.insert_erase (hh _ hi)]
  have hm : Set.MapsTo f (↑s) (↑(T.erase a)) := by
    intro i hi
    have ht : f i ∈ (P i).erase a := by rw [hf i hi]; simp
    exact Finset.erase_subset_erase a (h.sub i hi) ht
  have hj : Set.InjOn f (↑s) := by
    intro i hi j hj heq
    by_contra hn
    have ht := h.common i hi j hj hn
    rw [hg i hi,heq,← hg j hj,Finset.inter_self,h.two _ hj] at ht
    contradiction
  exact ⟨a,ha,f,⟨hm,hj,Finset.surjOn_of_injOn_of_card_le _ hm hj
    (by rw [Finset.card_erase_of_mem ha,he]; omega)⟩,hg⟩

end Clique

end
end Leech24.Frame
