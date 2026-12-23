import Leech24.ColumnMatch

/-!
# Transport of the right-hand projection and the parity of the left intersection
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C D : BCode} {O T : Finset Ax} {i j : Ax}

namespace OutsideMatch

variable (m : OutsideMatch C D O T) {c d u v : Word}

def right (c : Word) := (supp c ∩ Oᶜ).image m.f
def Agrees (c d : Word) := ∀ i ∈ Oᶜ, i ∈ supp c ↔ m.f i ∈ supp d

theorem right_size (c : Word) : (m.right c).card = width c Oᶜ :=
  Finset.card_image_of_injOn (m.bij.injOn.mono
    (show ↑(supp c ∩ Oᶜ : Finset Ax) ⊆ ↑(Oᶜ:Finset Ax) from Finset.inter_subset_right))

theorem right_subset (c : Word) : m.right c ⊆ Tᶜ := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact m.bij.mapsTo (Finset.mem_inter.mp hj).2

theorem right_test (c : Word) (hi : i ∈ Oᶜ) : m.f i ∈ m.right c ↔ i ∈ supp c := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    obtain ⟨hj,hh⟩ := Finset.mem_inter.mp hj
    rwa [← m.bij.injOn hh hi he]
  · intro hx; exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hx,hi⟩)

theorem agrees_of_right (he : supp d ∩ Tᶜ = m.right c) : m.Agrees c d := by
  intro i hi
  have ht : m.f i ∈ Tᶜ := m.bij.mapsTo hi
  rw [← m.right_test c hi,← he,Finset.mem_inter,and_iff_left ht]

theorem right_inter (c : Word) (ha : m.Agrees u v) :
    (m.right c ∩ supp v).card = (supp c ∩ supp u ∩ Oᶜ).card := by
  have he : m.right c ∩ supp v = (supp c ∩ supp u ∩ Oᶜ).image m.f := by
    ext j
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hh,hs⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_image.mpr ⟨i,Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨hh,(ha i hs).mpr hy⟩,hs⟩,rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hh,hs⟩ := Finset.mem_inter.mp hi
      obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hh
      exact ⟨(m.right_test _ hs).mpr hu,(ha i hs).mp hv⟩
  rw [he]
  exact Finset.card_image_of_injOn (m.bij.injOn.mono (fun _ hi => (Finset.mem_inter.mp hi).2))

theorem compatible (h : Marked C O) (hc : c ∈ C) (v : Word) (hv : v ∈ OnX D T) :
    2 ∣ (m.right c ∩ supp v).card := by
  obtain ⟨u,hu,ha⟩ := m.lift v hv
  rw [m.right_inter c (u := u) ha,Finset.inter_eq_left.mpr
    (Finset.inter_subset_right.trans hu.2)]
  have hh := h.orth hc hu.1
  rw [meet_card] at hh
  omega

theorem transport (h : Marked C O) (g : Marked D T) (hc : c ∈ C) :
    ∃ d ∈ D, supp d ∩ Tᶜ = m.right c := by
  exact g.toGolay.extend (m.right_subset c) (fun v hv hs => m.compatible h hc v ⟨hv,hs⟩)

theorem transport_pair (h : Marked C O) (g : Marked D T) (hc : c ∈ C)
    (hw : width c O = 2) :
    ∃ d ∈ D, supp d ∩ Tᶜ = m.right c ∧ width d T = 2 := by
  refine g.project_pair (m.right_subset c) (m.compatible h hc) ?_
  rw [m.right_size]
  have hx := width_partition c O
  have he := h.doubly _ hc
  rw [wt_card] at he
  omega

end OutsideMatch

end
end Leech24.Frame
