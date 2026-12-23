import Leech24.ProjectionCode

/-!
# A marked octad and the two complementary projections
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



structure Marked (C : BCode) (O : Finset Ax) : Prop extends Golay C where
  oct : word O ∈ C
  eight : O.card = 8

variable {C : BCode} {O t : Finset Ax} {c : Word}

theorem toggle_at (i : Ax) (c : Word) (O : Finset Ax) :
    i ∈ supp (c+word O) ↔ if i ∈ O then i ∉ supp c else i ∈ supp c := by
  have hh := congrFun (bits_add c (word O)) i
  simp only [Pi.add_apply,carry] at hh
  have he : bits (word O) i = if i ∈ O then 1 else 0 := by
    split
    next h => exact mem_supp.mp (by rwa [supp_word])
    next h =>
      have ha : i ∉ supp (word O) := by rwa [supp_word]
      rw [mem_supp] at ha
      exact (bits_cases _ _).resolve_right ha
  rw [he] at hh
  simp only [mem_supp]
  by_cases hi : i ∈ O <;> simp only [hi,if_pos,if_neg,not_false_eq_true,
    mul_one,mul_zero] at hh ⊢ <;> rcases bits_cases c i with hx|hx <;> omega

theorem toggle_inside (c : Word) (O : Finset Ax) :
    supp (c+word O) ∩ O = O \ (supp c ∩ O) := by
  ext i
  by_cases hi : i ∈ O <;> simp [-mem_supp,toggle_at,hi]

theorem toggle_outside (c : Word) (O : Finset Ax) :
    supp (c+word O) ∩ Oᶜ = supp c ∩ Oᶜ := by
  ext i
  by_cases hi : i ∈ O <;> simp [-mem_supp,toggle_at,hi]

theorem word_compl (O : Finset Ax) : word Oᶜ = 1+word O := by
  apply supp_inj
  ext i
  by_cases hi : i ∈ O <;> simp [-mem_supp,toggle_at,hi]

theorem Marked.outsize (h : Marked C O) : (Oᶜ:Finset Ax).card = 16 := by
  simp [Finset.card_compl,h.eight,Ax]

theorem Marked.comp (h : Marked C O) : word Oᶜ ∈ C := by
  rw [word_compl]; exact C.add_mem h.one h.oct

theorem Golay.eight_le (h : Golay C) (hc : c ∈ C) (hn : c ≠ 0) :
    8 ≤ (supp c).card := by
  have ht := h.dist _ hc hn
  rw [wt_card] at ht
  omega

theorem Marked.inside (h : Marked C O) (hc : c ∈ C) (hs : supp c ⊆ O) :
    c = 0 ∨ c = word O := by
  by_cases hn : c=0
  · exact Or.inl hn
  right
  apply supp_inj
  rw [supp_word]
  exact Finset.eq_of_subset_of_card_le hs (h.eight.le.trans (h.eight_le hc hn))

theorem Marked.project (h : Marked C O) (hu : t ⊆ O) (he : 2 ∣ t.card) :
    ∃ c ∈ C, supp c ∩ O = t := by
  refine h.toGolay.extend hu ?_
  intro x hx hs
  rcases h.inside hx hs with rfl|rfl
  · simp
  · rw [supp_word,Finset.inter_eq_left.mpr hu]; exact he

theorem Marked.project_pair (h : Marked C O) (ht : t ⊆ Oᶜ)
    (hm : ∀ d ∈ Short C Oᶜ, 2 ∣ (t ∩ supp d).card) (hw : t.card % 4 = 2) :
    ∃ c ∈ C, supp c ∩ Oᶜ = t ∧ width c O = 2 := by
  obtain ⟨d,hd,he⟩ := h.toGolay.extend ht (fun x hx hs => hm x ⟨hx,hs⟩)
  have hx := h.doubly _ hd
  rw [wt_card] at hx
  have hv : width d Oᶜ = t.card := congrArg Finset.card he
  have hh := width_partition d O
  have ht' := (width_bound d O).trans h.eight.le
  rcases (show width d O = 2 ∨ width d O = 6 by omega) with hr|hr
  · exact ⟨d,hd,he,hr⟩
  refine ⟨d+word O,C.add_mem hd h.oct,(toggle_outside d O).trans he,?_⟩
  rw [width,toggle_inside,Finset.card_sdiff_of_subset Finset.inter_subset_right,h.eight]
  change 8-width d O = 2
  omega

end
end Leech24.Frame
