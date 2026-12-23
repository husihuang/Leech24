import Leech24.CheckColumns
import Leech24.ShortSizes

/-!
# Restricted weights and a lower bound on the shortened code
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def width (c : Word) (s : Finset Ax) := (supp c ∩ s).card
def trim (s : Finset Ax) (c : Word) : Word := fun i => if i ∈ s then c i else 0

theorem trim_supp (s : Finset Ax) (c : Word) : supp (trim s c) = supp c ∩ s := by
  ext i
  rw [Finset.mem_inter,coord_supp,coord_supp]
  by_cases h : i ∈ s <;> simp [trim,h]

theorem trim_weight (s : Finset Ax) (c : Word) : (supp (trim s c)).card = width c s := by
  rw [trim_supp]; rfl

theorem trim_add (s : Finset Ax) (c d : Word) : trim s (c+d) = trim s c + trim s d := by
  ext i
  by_cases h : i ∈ s <;> simp [trim,h]

theorem width_union {s t : Finset Ax} (h : Disjoint s t) (c : Word) :
    width c (s ∪ t) = width c s + width c t := by
  unfold width
  rw [Finset.inter_union_distrib_left,Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.inter_subset_right) (Finset.inter_subset_right) h)]

theorem width_partition (c : Word) (s : Finset Ax) :
    width c s + width c sᶜ = (supp c).card := by
  rw [← width_union disjoint_compl_right,show s ∪ sᶜ = Finset.univ from sup_compl_eq_top]
  simp [width]

theorem width_zero {c : Word} {s : Finset Ax} : width c s = 0 ↔ Disjoint (supp c) s := by
  rw [width,Finset.card_eq_zero,Finset.disjoint_iff_inter_eq_empty]

theorem width_bound (c : Word) (s : Finset Ax) : width c s ≤ s.card :=
  Finset.card_le_card Finset.inter_subset_right

theorem outside_iff (c : Word) (s : Finset Ax) : supp c ∩ sᶜ = ∅ ↔ supp c ⊆ s := by
  rw [← Finset.disjoint_iff_inter_eq_empty,Finset.disjoint_left]
  simp only [Finset.mem_compl,not_not]
  exact Iff.rfl

variable {N : Submodule ℤ Space} {w : Word}

theorem BlockWord.even_outside (h : BlockWord N w) (hs : SelfOrth N)
    {c : Word} (hc : c ∈ code N) : 2 ∣ width c (supp w)ᶜ := by
  have ht := h.exact_grid.even_wt hc
  have hu := hs _ hc _ h.mem
  rw [wt_card] at ht
  rw [meet_card] at hu
  have he := width_partition c (supp w)
  unfold width at *
  omega

theorem BlockWord.size_lower (h : BlockWord N w) :
    2048 ≤ 2 ^ (24 - (supp w).card) * shortSize N w := by
  let r := (supp w)ᶜ
  have he := short_syndrome (C := code N) (s := supp w) (r := r)
    (fun c _ => outside_iff c (supp w))
  have hr : r.card = 24 - (supp w).card := by simp [r,Ax,Finset.card_compl]
  rw [hr] at he
  rw [shortSize,block,← he]
  by_cases hs : Nat.card (code N) < 2048
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < r.card by
      have := h.sizes
      omega)
    have hn : checkCol (code N) r i ≠ 0 := by
      intro hz
      obtain ⟨c,hc,ht⟩ := zero_check hi hz
      have he' : 2 ∣ width c r := h.even_outside (h.orth hs) hc
      rw [width,ht,Finset.card_singleton] at he'
      omega
    exact Nat.mul_le_mul (at_least_two hn) h.big
  · exact le_trans (le_of_not_gt hs) (Nat.le_mul_of_pos_left _ Nat.card_pos)

end
end Leech24.Frame
