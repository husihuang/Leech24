import Leech24.MarkedIso

/-!
# Permutation uniqueness of the binary code, with an optional marked octad
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C D : BCode} {O T : Finset Ax} {i j : Ax}

theorem Golay.marked_through (h : Golay C) {s : Finset Ax} (hs : s.card ≤ 5) :
    ∃ O, Marked C O ∧ s ⊆ O := by
  obtain ⟨t,hst,_,ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s)
    hs (by simp [Ax])
  obtain ⟨c,hc,htc⟩ := octad_through h.recovered_good.dist h.recovered_good.size ht
  refine ⟨supp c,⟨h,?_,hc.2⟩,hst.trans htc⟩
  rw [word_supp,← h.recovery]
  exact hc.1

theorem Golay.marked (h : Golay C) : ∃ O, Marked C O := by
  obtain ⟨O,hO,_⟩ := h.marked_through (s := ∅) (by simp)
  exact ⟨O,hO⟩

theorem golay_uniqueness (h : Golay C) (g : Golay D) : ∃ e, CodeIso C D e := by
  obtain ⟨O,hO⟩ := h.marked
  obtain ⟨T,hT⟩ := g.marked
  obtain ⟨e,he,_⟩ := marked_iso hO hT
  exact ⟨e,he⟩

variable {e f : Equiv.Perm Ax} {A : BCode}

theorem CodeIso.symm (h : CodeIso C D e) : CodeIso D C e.symm := by
  intro x
  rw [h]
  exact (congrArg (fun y => y ∈ D) (relabel_inv e.symm x).symm).to_iff

theorem CodeIso.trans (h : CodeIso C D e) (g : CodeIso D A f) : CodeIso C A (e.trans f) :=
  fun x => (h x).trans (g _)

theorem CodeIso.refl (C : BCode) : CodeIso C C (Equiv.refl Ax) := fun _ => Iff.rfl

theorem relabel_supp (e : Equiv.Perm Ax) (c : Word) :
    supp (relabel e c) = (supp c).image e := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [coord_supp,relabel_apply,← coord_supp]
  exact ⟨Finset.mem_image_of_mem _,fun h => by
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
    exact e.injective he ▸ hk⟩

theorem CodeIso.marked (he : CodeIso C C e) (h : Marked C O) :
    Marked C (O.image e) := by
  refine ⟨h.toGolay,?_,(Finset.card_image_of_injective O e.injective).trans h.eight⟩
  have ht := (he _).mp h.oct
  rw [← word_supp (relabel e (word O)),relabel_supp,supp_word] at ht
  exact ht

end
end Leech24.Frame
