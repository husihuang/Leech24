import Leech24.DyadicModel

/-!
# Support calculus and Hamming distances on the recovered code
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {c d : Word}

def word (s : Finset Ax) := red (mask s)

@[simp] theorem supp_word (s : Finset Ax) : supp (word s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [supp,word,mask_at,h]

@[simp] theorem word_supp (c : Word) : word (supp c) = c := by
  rw [word,mask_supp,red_bits]

theorem supp_inj : Function.Injective supp :=
  Function.LeftInverse.injective word_supp

theorem supp_size (hd : DistanceEight N) (hc : c ∈ code N) (h : c ≠ 0) :
    8 ≤ (supp c).card := by
  have hh := hd c hc h
  rw [wt_card] at hh
  omega

@[simp] theorem supp_zero : supp 0 = ∅ := by ext; simp [supp]
@[simp] theorem supp_one : supp 1 = Finset.univ := by ext; simp [supp]

theorem double_word (c : Word) : c+c = 0 := by
  ext i
  exact (by decide : ∀ x : ZMod 2, x+x = 0) (c i)

theorem neg_word (c : Word) : -c = c := (eq_neg_of_add_eq_zero_left (double_word c)).symm

theorem add_inj_zero {c d : Word} : c+d = 0 ↔ c = d := by
  rw [← eq_neg_iff_add_eq_zero,neg_word]

theorem sub_supp (c d : Word) : supp (c-d) ⊆ supp c ∪ supp d := by
  intro i hi
  by_contra he
  simp only [supp,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    not_or,ne_eq,not_not] at he
  simp [supp,he.1,he.2] at hi

theorem meet_card (c d : Word) : meet c d = ((supp c ∩ supp d).card:ℤ) := by
  have he : carry c d = mask (supp c ∩ supp d) := by
    ext i
    simp only [carry,mask_at,Finset.mem_inter,mem_supp]
    rcases bits_cases c i with h|h <;> rcases bits_cases d i with h'|h' <;> simp [h,h']
  change tot (carry c d) = _
  rw [he,tot_mask]

theorem support_identity (c d : Word) :
    (supp (c+d)).card + 2*(supp c ∩ supp d).card = (supp c).card + (supp d).card := by
  have he := wt_add c d
  simp only [wt_card,meet_card] at he
  omega

theorem support_complement (c : Word) : (supp (c+1)).card + (supp c).card = 24 := by
  have he := support_identity c 1
  simp [Ax] at he
  omega

theorem noise_support (i : Ax) (v : Pattern i) : supp (noise i v) ⊆ insert i v.1.val := by
  intro j hj
  by_cases he : j = i
  · rw [he]; exact Finset.mem_insert_self _ _
  exact Finset.mem_insert_of_mem ((noise_ne v he).mp (Finset.mem_filter.mp hj).2)

theorem noise_small (i : Ax) (v : Pattern i) : (insert i v.1.val).card ≤ 4 := by
  have ht := mem_punctured.mp v.1.property
  rw [Finset.card_insert_of_notMem ht.1]
  omega

end
end Leech24.Frame
