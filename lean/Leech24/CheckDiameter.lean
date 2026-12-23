import Leech24.BinaryDiameter

/-!
# Distinct check columns cannot all collapse to one nonzero value
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {w c d : Word} {f r : Finset Ax}
  {i j p : Ax}

theorem pair_width (h : supp c ∩ r = {p,i}) (hi : i ≠ p) : width c r = 2 := by
  rw [width,h,Finset.card_pair hi.symm]

theorem difference_width (h : supp c ∩ r = {p,i}) (h' : supp d ∩ r = {p,j})
    (hi : i ≠ p) (hj : j ≠ p) (hn : i ≠ j) : width (c+d) r = 2 := by
  have hh := support_identity (trim r c) (trim r d)
  have he : ({p,i} : Finset Ax) ∩ {p,j} = {p} := by
    ext a
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h|h,h'|h'⟩ <;> first | assumption | exact (hn (h.symm.trans h')).elim
    · intro h; exact ⟨Or.inl h,Or.inl h⟩
  rw [← trim_add,trim_weight,trim_supp,trim_supp,h,h',he,Finset.card_singleton,
    Finset.card_pair hi.symm,Finset.card_pair hj.symm] at hh
  omega

theorem Shortest.col_ne (h : Shortest N w f) (hw : BlockWord N w)
    (hk : (supp w).card ≤ 10) (hi : i ∈ rest w f) :
    checkCol (code N) (rest w f) i ≠ 0 := by
  intro hz
  obtain ⟨c,hc,he⟩ := zero_check hi hz
  have hu : width c (rest w f) = 1 := by rw [width,he,Finset.card_singleton]
  have ha := h.projection hw hc (by omega)
  have ht := h.min c hc
  omega

theorem Shortest.column_pair (h : Shortest N w f) (hw : BlockWord N w)
    (hk : (supp w).card ≤ 10) (hc : c ∈ code N) (ht : width c (rest w f) = 2) :
    1 ≤ width c f ∧ width c f ≤ 2 := by
  have ha := h.projection hw hc (by omega)
  have hb := h.min c hc
  omega

theorem Shortest.equal_columns (h : Shortest N w f) (hw : BlockWord N w)
    (hk : (supp w).card ≤ 10) (hr : 0 < (rest w f).card)
    (he : Nat.card (Syndrome (code N) (rest w f)) ≤ 2) :
    (rest w f).card ≤ f.card + 2 := by
  let r := rest w f
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hr
  have hu : ∀ i : r.erase p, ∃ c ∈ code N, supp c ∩ r = {p,i.val} := by
    intro i
    obtain ⟨hn,hi⟩ := Finset.mem_erase.mp i.property
    exact equal_check hp hi hn.symm (unique_nonzero he
      (h.col_ne hw hk hp) (h.col_ne hw hk hi))
  choose v hv heq using hu
  have hn (i : r.erase p) : i.val ≠ p := (Finset.mem_erase.mp i.property).1
  have hp' : p ∉ f := fun hh => Finset.disjoint_left.mp (rest_disj w f) hh hp
  have ht := binary_diameter hp' v
    (fun i => h.column_pair hw hk (hv i) (pair_width (heq i) (hn i)))
    (fun i j hij => h.column_pair hw hk ((code N).add_mem (hv i) (hv j))
      (difference_width (heq i) (heq j) (hn i) (hn j) (fun he => hij (Subtype.ext he))))
  rw [Fintype.card_coe,Finset.card_erase_of_mem hp] at ht
  change (rest w f).card - 1 ≤ _ at ht
  omega

end
end Leech24.Frame
