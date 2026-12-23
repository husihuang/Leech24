import Leech24.MarkedOctad

/-!
# The shortened code on sixteen positions and its distinct columns
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C : BCode} {O : Finset Ax} {i j : Ax}

abbrev OnX (C : BCode) (O : Finset Ax) := Short C Oᶜ

namespace Marked

variable (h : Marked C O)

def full : OnX C O := ⟨word Oᶜ,h.comp,by rw [supp_word]⟩

theorem full_support : supp h.full.val = Oᶜ := supp_word _

theorem full_ne : h.full ≠ 0 := by
  intro he
  have hx := h.full_support
  rw [he,Submodule.coe_zero,supp_zero] at hx
  have hh := h.outsize
  rw [← hx] at hh
  contradiction

theorem full_bit (hi : i ∈ Oᶜ) : h.full.val i ≠ 0 :=
  coord_supp.mp (by rwa [h.full_support])

theorem outside_eight (c : OnX C O) (hn : c ≠ 0) (he : c ≠ h.full) :
    (supp c.val).card = 8 := by
  have ha := h.eight_le c.property.1 (fun hz => hn (Subtype.ext hz))
  have hb := h.eight_le (C.add_mem c.property.1 h.comp)
    (fun hz => he (Subtype.ext (add_inj_zero.mp hz)))
  have ht := support_identity c.val (word Oᶜ)
  rw [supp_word,Finset.inter_eq_left.mpr c.property.2,h.outsize] at ht
  omega

theorem outside_sum (c : OnX C O) :
    blockSum Oᶜ c.val = (if c = 0 then 16 else 0) - (if c = h.full then 16 else 0) := by
  rw [blockSum_eq c.property.2,wt_card,h.outsize]
  by_cases hz : c=0
  · rw [hz]
    norm_num [Ne.symm h.full_ne]
  by_cases he : c=h.full
  · rw [he,h.full_support,h.outsize]
    norm_num [h.full_ne]
  norm_num [hz,he,h.outside_eight c hz he]

include h in
theorem distinct_columns (hi : i ∈ Oᶜ) (hj : j ∈ Oᶜ) (hs : SameBit (OnX C O) i j) :
    i=j := by
  by_contra hn
  let t : Finset Ax := {i,j}
  have hw : t.card = 2 := Finset.card_pair hn
  have hm : ∀ x ∈ OnX C O, 2 ∣ (t ∩ supp x).card := by
    intro x hx
    have he : i ∈ supp x ↔ j ∈ supp x := by
      rw [coord_supp,coord_supp,ne_eq,ne_eq,← spin_eq_one,← spin_eq_one]
      exact not_congr (iff_of_eq (congrArg (fun z : ℝ => z=1) (hs ⟨x,hx⟩)))
    by_cases hh : i ∈ supp x
    · have hu : t ⊆ supp x := Finset.insert_subset hh (Finset.singleton_subset_iff.mpr (he.mp hh))
      rw [Finset.inter_eq_left.mpr hu,hw]
    have hd : Disjoint t (supp x) := by
      rw [Finset.disjoint_left]
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hh
      rw [Finset.mem_singleton.mp hk]
      exact mt he.mpr hh
    simp [Finset.disjoint_iff_inter_eq_empty.mp hd]
  obtain ⟨x,hx,h₁,h₂⟩ := h.project_pair
    (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)) hm (by rw [hw])
  have ht := width_partition x O
  have hu : width x Oᶜ = 2 := (congrArg Finset.card h₁).trans hw
  have hv := h.eight_le hx (by intro he; simp [he,width] at h₂)
  omega

include h in
theorem one_copy (hi : i ∈ Oᶜ) : multiplicity (OnX C O) Oᶜ i = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨i,?_⟩
  ext j
  rw [mem_copies,Finset.mem_singleton]
  exact ⟨fun hj => (h.distinct_columns hi hj.1 hj.2).symm,
    fun he => he.symm ▸ ⟨hi,fun _ => rfl⟩⟩

include h in
theorem outside_card : Nat.card (OnX C O) = 32 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (Oᶜ:Finset Ax).card by rw [h.outsize]; decide)
  have ht := column_total (OnX C O) Oᶜ i
  have hh : spin h.full.val i = -1 := by norm_num [spin,bit_eq_one.mpr (h.full_bit hi)]
  rw [h.one_copy hi] at ht
  simp only [h.outside_sum,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',if_pos (Finset.mem_univ _),hh,Nat.cast_one,one_mul] at ht
  have hz : spin (0:OnX C O).val i = 1 := spin_eq_one.mpr rfl
  rw [hz] at ht
  exact_mod_cast (show (Nat.card (OnX C O):ℝ) = 32 by linarith)

end Marked

end
end Leech24.Frame
