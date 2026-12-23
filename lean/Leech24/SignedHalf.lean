import Leech24.ParitySigns

/-!
# All admissible half-integer sign choices have the same ordinary norm
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def unitZ (i : Ax) : ZVec := Pi.single i 1
def basisVec (i : Ax) := iv (unitZ i)
def mask (s : Finset Ax) : ZVec := ∑ i ∈ s, unitZ i
def signedHalf (c : Word) (t : Finset Ax) := half c + iv (-mask t)

theorem mask_at (s : Finset Ax) (i : Ax) : mask s i = if i ∈ s then 1 else 0 := by
  simp [mask,unitZ,Finset.sum_apply,Pi.single_apply]

theorem tot_mask (s : Finset Ax) : tot (mask s) = s.card := by
  simp [tot_eq,mask_at]

@[simp] theorem tot_unitZ (i : Ax) : tot (unitZ i) = 1 := by
  simp [tot_eq,unitZ,Pi.single_apply]

theorem mask_supp (c : Word) : mask (supp c) = bits c := by
  ext i
  simp only [mask_at,mem_supp]
  rcases bits_cases c i with h|h <;> simp [h]

theorem half_sum (c : Word) : half c + half c = ∑ i ∈ supp c, basisVec i := by
  rw [half_double,← mask_supp,mask,map_sum]
  rfl

theorem signedHalf_twice (c : Word) (t : Finset Ax) :
    signedHalf c t + signedHalf c t = signSum basisVec (supp c) t := by
  rw [signedHalf,add_add_add_comm,half_sum,map_neg,mask,map_sum]
  unfold signSum basisVec
  abel

theorem signedHalf_norm {c : Word} {t : Finset Ax} (ht : t ⊆ supp c) :
    4*q (signedHalf c t) = (wt c:ℝ) := by
  rw [signedHalf,norm_rep,Int.cast_inj,normNum_eq,wt,tot_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply,Pi.neg_apply,mask_at]
  by_cases hi : i ∈ t
  · rw [if_pos hi,mem_supp.mp (ht hi)]; norm_num
  · rw [if_neg hi]
    rcases bits_cases c i with h|h <;> norm_num [h]

theorem wt_pos {c : Word} (hc : c ≠ 0) : 0 < wt c := by
  have hn : (supp c).Nonempty := by
    by_contra h
    apply hc
    ext i
    by_contra h₁
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h₁⟩⟩
  rw [wt_card]
  exact_mod_cast Finset.card_pos.mpr hn

theorem signedHalf_ne {c : Word} (hc : c ≠ 0) {t : Finset Ax} (ht : t ⊆ supp c) :
    signedHalf c t ≠ 0 := by
  intro he
  have h := signedHalf_norm ht
  rw [he,q_zero,mul_zero] at h
  exact (show (0:ℝ) < wt c by exact_mod_cast wt_pos hc).ne h

variable {N : Submodule ℤ Space}

theorem ExactGrid.signed_iff (hN : ExactGrid N) (c : code N) (t : Finset Ax) :
    signedHalf c.val t ∈ N ↔ 2 ∣ (t.card:ℤ) - offsetInt c := by
  rw [signedHalf,hN.offset_iff,map_neg,tot_mask]
  omega

end
end Leech24.Frame
