import Leech24.CodeDistance
import Mathlib.Data.Finset.Powerset

/-!
# Punctured Hamming balls and the perfect-code equality case
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def punctured (i : Ax) : Finset (Finset Ax) :=
  (Finset.range 4).biUnion fun n => (Finset.univ.erase i).powersetCard n

theorem mem_punctured {i : Ax} {s : Finset Ax} :
    s ∈ punctured i ↔ i ∉ s ∧ s.card ≤ 3 := by
  rw [punctured,Finset.mem_biUnion]
  constructor
  · rintro ⟨n,hn,h⟩
    rw [Finset.mem_range] at hn
    obtain ⟨hh,he⟩ := Finset.mem_powersetCard.mp h
    exact ⟨fun hi => (Finset.mem_erase.mp (hh hi)).1 rfl,by omega⟩
  · rintro ⟨h,hs⟩
    refine ⟨s.card,Finset.mem_range.mpr (by omega),Finset.mem_powersetCard.mpr ⟨?_,rfl⟩⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he => h (he ▸ hx),Finset.mem_univ _⟩

theorem punctured_size (i : Ax) : (punctured i).card = 2048 := by
  have hd : ((Finset.range 4 : Finset ℕ): Set ℕ).PairwiseDisjoint
      (fun n => (Finset.univ.erase i).powersetCard n) := by
    intro n _ m _ h
    exact Finset.disjoint_left.mpr fun _ hs ht =>
      h ((Finset.mem_powersetCard.mp hs).2.symm.trans (Finset.mem_powersetCard.mp ht).2)
  rw [punctured,Finset.card_biUnion hd]
  simp only [Finset.card_powersetCard,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin]
  decide

abbrev Pattern (i : Ax) := ↥(punctured i) × ZMod 2

def noise (i : Ax) (v : Pattern i) : Word :=
  fun j => if j = i then v.2 else red (mask v.1.val) j

theorem noise_ne {i : Ax} (v : Pattern i) {j : Ax} (h : j ≠ i) :
    noise i v j ≠ 0 ↔ j ∈ v.1.val := by
  by_cases hj : j ∈ v.1.val <;> simp [noise,h,mask_at,hj]

theorem noise_injective (i : Ax) : Function.Injective (noise i) := by
  intro v w h
  apply Prod.ext
  · apply Subtype.ext
    ext j
    by_cases hj : j = i
    · subst j
      exact iff_of_false (mem_punctured.mp v.1.property).1 (mem_punctured.mp w.1.property).1
    · rw [← noise_ne v hj,← noise_ne w hj,h]
  · simpa [noise] using congrFun h i

theorem noise_distance (i : Ax) (v w : Pattern i) :
    (supp (noise i v - noise i w)).card ≤ 7 := by
  have hs : supp (noise i v - noise i w) ⊆ insert i (v.1.val ∪ w.1.val) := by
    intro j hj
    have hv := (Finset.mem_filter.mp hj).2
    by_contra he
    simp only [Finset.mem_insert,Finset.mem_union,not_or] at he
    exact hv (by simp only [Pi.sub_apply,not_not.mp (mt (noise_ne v he.1).mp he.2.1),
      not_not.mp (mt (noise_ne w he.1).mp he.2.2),sub_zero])
  have hh := Finset.card_le_card hs
  have hi := Finset.card_insert_le i (v.1.val ∪ w.1.val)
  have hu := Finset.card_union_le v.1.val w.1.val
  have hl := (mem_punctured.mp v.1.property).2
  have hr := (mem_punctured.mp w.1.property).2
  omega

variable {N : Submodule ℤ Space}

def decodeMap (N : Submodule ℤ Space) (i : Ax) (v : code N × Pattern i) : Word :=
  v.1.val + noise i v.2

theorem decoding_inj (hd : DistanceEight N) (i : Ax) : Function.Injective (decodeMap N i) := by
  rintro ⟨c,v⟩ ⟨d,w⟩ he
  change c.val + noise i v = d.val + noise i w at he
  have h : c = d := by
    by_contra hn
    have ht := hd _ ((code N).sub_mem c.property d.property)
      (sub_ne_zero.mpr (fun h => hn (Subtype.ext h)))
    have he' : c.val-d.val = noise i w-noise i v := by
      rw [sub_eq_sub_iff_add_eq_add,he,add_comm]
    rw [he',wt_card] at ht
    have hh := noise_distance i w v
    omega
  subst d
  exact Prod.ext rfl (noise_injective i (add_left_cancel he))

theorem pattern_size (i : Ax) : Nat.card (Pattern i) = 4096 := by
  simp [Pattern,Nat.card_eq_fintype_card,ZMod.card,punctured_size]

theorem word_size : Nat.card Word = 2^24 := by
  simp [Word,Ax,Nat.card_eq_fintype_card,ZMod.card]

theorem code_size (hd : DistanceEight N) : Nat.card (code N) ≤ 4096 := by
  have hh := Nat.card_le_card_of_injective _ (decoding_inj hd 0)
  rw [Nat.card_prod,pattern_size,word_size] at hh
  omega

theorem perfect (hd : DistanceEight N) (h : Nat.card (code N) = 4096) (i : Ax) :
    Function.Bijective (decodeMap N i) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨decoding_inj hd i,?_⟩
  rw [Nat.card_prod,pattern_size,h,word_size]
  decide

end
end Leech24.Frame
