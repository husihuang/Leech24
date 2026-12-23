import Leech24.OctadTransport

/-!
# Pairwise intersections survive the identification of complementary projections
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C D : BCode} {O T : Finset Ax} {i j : Ax}

theorem inside_count (h : Marked C O) {c u : Word} (hc : c ∈ C) (hu : u ∈ C) :
    2 ∣ (supp c ∩ O ∩ (supp u ∩ O)).card + (supp c ∩ supp u ∩ Oᶜ).card := by
  have hi := h.orth hc hu
  rw [meet_card] at hi
  have he := width_partition (word (supp c ∩ supp u)) O
  simp only [width,supp_word] at he
  have eq : supp c ∩ O ∩ (supp u ∩ O) = supp c ∩ supp u ∩ O := by
    ext; simp only [Finset.mem_inter]; tauto
  rw [eq,he]
  omega

theorem OutsideMatch.interParity (m : OutsideMatch C D O T)
    (h : Marked C O) (g : Marked D T) {c d u v : Word}
    (hc : c ∈ C) (hu : u ∈ C) (hd : d ∈ D) (hv : v ∈ D)
    (he : supp d ∩ Tᶜ = m.right c) (he' : supp v ∩ Tᶜ = m.right u) :
    (supp c ∩ O ∩ (supp u ∩ O)).card % 2 =
      (supp d ∩ T ∩ (supp v ∩ T)).card % 2 := by
  have hp := inside_count h hc hu
  have hq := inside_count g hd hv
  have hh := m.right_inter c (m.agrees_of_right he')
  rw [← he,Finset.inter_right_comm] at hh
  omega

theorem pair_overlap {k : Ax} (he : j ≠ k) :
    ({i,j} ∩ ({i,k}:Finset Ax)).card = 1 := by
  have hh : {i,j} ∩ ({i,k}:Finset Ax) = {i} := by
    ext a
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    grind
  rw [hh,Finset.card_singleton]

theorem odd_overlap {a b : Finset Ax} (ha : a.card = 2) (hh : (a ∩ b).card % 2 = 1) :
    (a ∩ b).card = 1 := by
  have ht := Finset.card_le_card (show a ∩ b ⊆ a from Finset.inter_subset_left)
  omega

theorem pair_card_test {i j : Ax} (h : i ≠ j) (a : Finset Ax) :
    ((a ∩ ({i,j}:Finset Ax)).card % 2 = 0) ↔ (i ∈ a ↔ j ∈ a) := by
  by_cases hi : i ∈ a <;> by_cases hj : j ∈ a
  · have hh : ({i,j}:Finset Ax) ⊆ a :=
      Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    rw [Finset.inter_eq_right.mpr hh,Finset.card_pair h]
    simp [hi,hj]
  · have hh : a ∩ ({i,j}:Finset Ax) = {i} := by ext; simp; grind
    rw [hh]
    simp [hi,hj]
  · have hh : a ∩ ({i,j}:Finset Ax) = {j} := by ext; simp; grind
    rw [hh]
    simp [hi,hj]
  · have hh : a ∩ ({i,j}:Finset Ax) = ∅ := by ext; simp; grind
    rw [hh]
    simp [hi,hj]

end
end Leech24.Frame
