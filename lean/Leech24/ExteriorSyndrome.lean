import Leech24.Exterior

/-!
# The check space for the remaining coordinates
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {w c : Word} {f : Finset Ax}

theorem rest_size (hd : Disjoint (supp w) f) :
    (rest w f).card = 24 - ((supp w).card + f.card) := by
  rw [rest,Finset.card_compl,Finset.card_union_of_disjoint hd]
  simp [Ax]

theorem rest_total (hd : Disjoint (supp w) f) :
    (supp w).card + f.card + (rest w f).card = 24 := by
  have ht := Finset.card_le_univ (supp w ∪ f)
  rw [Finset.card_union_of_disjoint hd,show Fintype.card Ax = 24 by simp [Ax]] at ht
  rw [rest_size hd]
  omega

theorem Shortest.no_rest (h : Shortest N w f) (hc : c ∈ code N) :
    supp c ∩ rest w f = ∅ ↔ supp c ⊆ supp w := by
  have he := width_union (rest_disj w f) c
  rw [rest_part h.disj] at he
  have hm := h.min _ hc
  rw [← outside_iff,← Finset.card_eq_zero,← Finset.card_eq_zero (s := supp c ∩ (supp w)ᶜ)]
  change width c (rest w f) = 0 ↔ width c (supp w)ᶜ = 0
  omega

theorem Shortest.card (h : Shortest N w f) :
    Nat.card (Syndrome (code N) (rest w f)) * Nat.card (code N) =
      2 ^ (rest w f).card * shortSize N w :=
  short_syndrome (fun _ hc => h.no_rest hc)

theorem Shortest.number (h : Shortest N w f) (hw : BlockWord N w) :
    1024 ≤ 2 ^ (24 - ((supp w).card + f.card)) * shortSize N w := by
  rw [← rest_size h.disj,← h.card]
  exact hw.big.trans (Nat.le_mul_of_pos_left _ Nat.card_pos)

def maxExterior (k : ℕ) := if k < 16 then 15-k else if k=16 then 3 else 1

set_option maxHeartbeats 1600000 in
theorem exterior_table : ∀ k m : Fin 25,
    8 ≤ k.val → k.val ≤ 22 → 2 ∣ k.val → k.val + m.val ≤ 24 →
    1024 ≤ 2^(24-(k.val+m.val))*maxShort k.val → m.val ≤ maxExterior k.val := by
  decide +kernel

theorem Shortest.bound (h : Shortest N w f) (hw : BlockWord N w) :
    f.card ≤ maxExterior (supp w).card := by
  have ht := rest_total h.disj
  have hk := hw.sizes
  exact exterior_table ⟨(supp w).card,by omega⟩ ⟨f.card,by omega⟩ (by dsimp; omega)
    (by dsimp; omega) hw.even_card (by dsimp; omega)
    ((h.number hw).trans (Nat.mul_le_mul_left _ hw.size_upper))

theorem BlockWord.projected_weight (h : BlockWord N w)
    (hc : c ∈ code N) (ht : 0 < width c (supp w)ᶜ) :
    8 ≤ width c (supp w) + width c (supp w)ᶜ ∧
    8 + width c (supp w) ≤ (supp w).card + width c (supp w)ᶜ := by
  have hn : c ≠ 0 := by rintro rfl; simp [width] at ht
  have he : c ≠ w := by
    rintro rfl
    have hu : width c (supp c)ᶜ = 0 := width_zero.mpr disjoint_compl_right
    omega
  have hv := supp_size h.distance ((code N).add_mem hc h.mem) (mt add_inj_zero.mp he)
  have ha := support_identity c w
  have hh := width_partition c (supp w)
  change _ + 2 * width c (supp w) = _ at ha
  exact ⟨hh.symm ▸ supp_size h.distance hc hn,by omega⟩

theorem Shortest.projection (h : Shortest N w f) (hw : BlockWord N w)
    (hc : c ∈ code N) (hr : 0 < width c (rest w f)) :
    16 ≤ (supp w).card + 2*(width c f + width c (rest w f)) := by
  have he := width_union (rest_disj w f) c
  rw [rest_part h.disj] at he
  have ht := hw.projected_weight hc (by omega)
  omega

end
end Leech24.Frame
