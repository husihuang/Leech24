import Leech24.CheckDiameter

/-!
# A second shortest representative in each remaining small case
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {w a : Word} {f : Finset Ax}

theorem Shortest.small_index (h : Shortest N w f) (hw : BlockWord N w)
    (hk : (supp w).card < 16) :
    Nat.card (Syndrome (code N) (rest w f)) * 1024 ≤ 2^(rest w f).card * 2 := by
  have h' := h.card
  rw [shortSize,hw.short_small hk] at h'
  exact (Nat.mul_le_mul_left _ hw.big).trans h'.le

theorem Shortest.small_rest (h : Shortest N w f) (hw : BlockWord N w)
    (hk : (supp w).card ≤ 10) : 11 ≤ (rest w f).card := by
  have hs := h.small_index hw (by omega)
  have hv := h.bound hw
  rw [maxExterior,if_pos (by omega)] at hv
  have ht := rest_total h.disj
  have hl : 8 ≤ (supp w).card := by have := hw.sizes; omega
  by_contra! hu
  have he := Nat.pow_le_pow_right (n := 2) (by decide) (show (rest w f).card ≤ 10 by omega)
  have hi := h.equal_columns hw hk (by omega) (by omega)
  have hr : (rest w f).card = 9 := by omega
  obtain ⟨i,him⟩ := Finset.card_pos.mp (show 0 < (rest w f).card by omega)
  have ht' := at_least_two (h.col_ne hw hk him)
  rw [hr] at hs
  omega

theorem Shortest.pair_exists (h : Shortest N w f) (hw : BlockWord N w)
    (hk : (supp w).card = 8) (hf : f.card = 5) :
    ∃ c ∈ code N, width c (rest w f) = 2 := by
  let r := rest w f
  have hr : (rest w f).card = 11 := by rw [rest_size h.disj,hk,hf]
  have hs := h.small_index hw (by omega)
  rw [hr] at hs
  have he : Nat.card (Syndrome (code N) r) ≤ 4 := by unfold r; omega
  letI := Fintype.ofFinite (Syndrome (code N) r)
  have ht : (Finset.univ : Finset (Syndrome (code N) r)).card < r.card := by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card]
    exact lt_of_le_of_lt he (by change 4 < (rest w f).card; omega)
  obtain ⟨i,hi,j,hj,hn,hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to ht
    (f := checkCol (code N) r) (fun i _ => Finset.mem_univ _)
  obtain ⟨c,hc,hc'⟩ := equal_check hi hj hn hij
  exact ⟨c,hc,pair_width hc' hn.symm⟩

theorem Shortest.single_exists (h : Shortest N w f) (hw : BlockWord N w)
    (hk : (supp w).card = 12) (hf : f.card = 3) :
    ∃ c ∈ code N, width c (rest w f) = 1 := by
  have hr : (rest w f).card = 9 := by rw [rest_size h.disj,hk,hf]
  have hs := h.small_index hw (by omega)
  rw [hr] at hs
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (rest w f).card by omega)
  have he : checkCol (code N) (rest w f) i = 0 := by
    by_contra hn
    have := at_least_two hn
    omega
  obtain ⟨c,hc,hc'⟩ := zero_check hi he
  exact ⟨c,hc,by rw [width,hc',Finset.card_singleton]⟩

theorem second_exterior (hh : Shortest N w (exterior w a)) (hw : BlockWord N w)
    (h : ((supp w).card = 8 ∧ (exterior w a).card = 5) ∨
      ((supp w).card = 12 ∧ (exterior w a).card = 3)) :
    ∃ c ∈ code N, (exterior w (a+c)).card = (exterior w a).card ∧
      2 * width c (supp w) = (supp w).card := by
  have he : ∃ c ∈ code N, 0 < width c (rest w (exterior w a)) ∧
      (supp w).card + 4*width c (rest w (exterior w a)) = 16 := by
    rcases h with ⟨hk,hf⟩|⟨hk,hf⟩
    · obtain ⟨c,hc,ht⟩ := hh.pair_exists hw hk hf
      exact ⟨c,hc,by omega,by omega⟩
    · obtain ⟨c,hc,ht⟩ := hh.single_exists hw hk hf
      exact ⟨c,hc,by omega,by omega⟩
  obtain ⟨c,hc,hp,ht⟩ := he
  have hu := width_union (rest_disj w (exterior w a)) c
  rw [rest_part hh.disj] at hu
  have hl := hw.projected_weight hc (by omega)
  have hm := hh.min c hc
  have hd := exterior_change w a c
  exact ⟨c,hc,by omega,by omega⟩

end
end Leech24.Frame
