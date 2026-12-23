import Leech24.WordSupport

/-!
# A direct construction of the unique octad through five points
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {c d : Word} {s : Finset Ax}

def Octad (N : Submodule ℤ Space) (c : Word) := c ∈ code N ∧ (supp c).card = 8

theorem octad_through (hd : DistanceEight N) (hc : Nat.card (code N) = 4096)
    (hs : s.card = 5) : ∃ c, Octad N c ∧ s ⊆ supp c := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  let t := s.erase i
  have ht : t.card = 4 := by rw [Finset.card_erase_of_mem hi,hs]
  have hti : i ∉ t := Finset.notMem_erase _ _
  obtain ⟨⟨c,v⟩,he⟩ := (perfect hd hc i).2 (word t)
  change c.val + noise i v = word t at he
  have hv := noise_support i v
  have hn : c.val ≠ 0 := by
    intro hz
    rw [hz,zero_add] at he
    rw [he,supp_word] at hv
    have hsub : t ⊆ v.1.val := by
      intro j hj
      exact (Finset.mem_insert.mp (hv hj)).resolve_left (by rintro rfl; exact hti hj)
    have := Finset.card_le_card hsub
    have := (mem_punctured.mp v.1.property).2
    omega
  have hsub : supp c.val ⊆ t ∪ insert i v.1.val := by
    have hc' : c.val = word t - noise i v := by rw [← he,add_sub_cancel_right]
    rw [hc']
    have hh := sub_supp (word t) (noise i v)
    rw [supp_word] at hh
    exact hh.trans (Finset.union_subset_union (Finset.Subset.refl _) hv)
  have hl := supp_size hd c.property hn
  have hu := (Finset.card_union_le t (insert i v.1.val)).trans
    (Nat.add_le_add ht.le (noise_small i v))
  have ha := Finset.eq_of_subset_of_card_le hsub (hu.trans hl)
  refine ⟨c.val,⟨c.property,le_antisymm ((Finset.card_le_card hsub).trans hu) hl⟩,?_⟩
  rw [ha]
  intro j hj
  by_cases hji : j = i
  · subst j; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hji,hj⟩)

theorem octad_unique (hd : DistanceEight N) (hc : Octad N c) (hd' : Octad N d)
    (hs : s.card = 5) (h₁ : s ⊆ supp c) (h₂ : s ⊆ supp d) : c = d := by
  by_contra h
  have hx := supp_size hd ((code N).add_mem hc.1 hd'.1) (mt add_inj_zero.mp h)
  have ht := Finset.card_le_card (Finset.subset_inter h₁ h₂)
  have he := support_identity c d
  rw [hc.2,hd'.2] at he
  omega

theorem steiner (hd : DistanceEight N) (hc : Nat.card (code N) = 4096)
    (hs : s.card = 5) : ∃! c, Octad N c ∧ s ⊆ supp c := by
  obtain ⟨c,ho,hv⟩ := octad_through hd hc hs
  exact ⟨c,⟨ho,hv⟩,fun _ hh => octad_unique hd hh.1 ho hs hh.2 hv⟩

theorem exclude_ten (hd : DistanceEight N) (hc : Nat.card (code N) = 4096)
    (ho : SelfOrth N) (hw : c ∈ code N) : (supp c).card ≠ 10 := by
  intro h
  obtain ⟨t,ht,hs⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (supp c).card by omega)
  obtain ⟨d,h₁,h₂⟩ := octad_through hd hc hs
  have hm := ho c hw d h₁.1
  rw [meet_card] at hm
  have h₃ := Finset.card_le_card (Finset.subset_inter ht h₂)
  have he := support_identity c d
  rw [h,h₁.2] at he
  have hn : c ≠ d := by intro hv; rw [hv,h₁.2] at h; omega
  have hf := supp_size hd ((code N).add_mem hw h₁.1) (mt add_inj_zero.mp hn)
  omega

end
end Leech24.Frame
