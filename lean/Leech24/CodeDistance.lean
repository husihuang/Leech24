import Leech24.SignedHalf

/-!
# Obtaining minimum distance eight from the deformed minimum
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V}

def LargeImage (N : Submodule ℤ Space) (F : Space →ₗ[ℝ] V) :=
  ∀ x ∈ N, x ≠ 0 → 2 ≤ q (F x)
def devDiag (F : Space →ₗ[ℝ] V) (i : Ax) := q (F (basisVec i))-1
def budget (F : Space →ₗ[ℝ] V) := ∑ i, max (devDiag F i) 0

theorem ExactGrid.one_signed (hN : ExactGrid N) (c : code N) (hc : c.val ≠ 0) :
    ∃ t ⊆ supp c.val, signedHalf c.val t ∈ N := by
  have hs := wt_pos hc
  rw [wt_card] at hs
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (supp c.val).card by omega)
  by_cases h : 2 ∣ offsetInt c
  · exact ⟨∅,Finset.empty_subset _, (hN.signed_iff c ∅).mpr (by simp; omega)⟩
  · exact ⟨{i},Finset.singleton_subset_iff.mpr hi,(hN.signed_iff c {i}).mpr (by simp; omega)⟩

theorem support_size (hN : ExactGrid N) (hm : MinSq (N : Set Space) (8/7))
    (c : code N) (hc : c.val ≠ 0) : 5 ≤ (supp c.val).card := by
  obtain ⟨t,ht,he⟩ := hN.one_signed c hc
  have hh := hm _ he (signedHalf_ne hc ht)
  have h₁ : (4:ℝ) < (wt c.val:ℝ) := by linarith [signedHalf_norm ht]
  have h₂ : (4:ℤ) < wt c.val := by exact_mod_cast h₁
  rw [wt_card] at h₂
  omega

theorem image_sign (hN : ExactGrid N) (hF : LargeImage N F) (c : code N) (hc : c.val ≠ 0) :
    SignLower (fun i => F (basisVec i)) (supp c.val) 0 (offsetInt c) 8 := by
  intro t ht he
  have hh := hF _ ((hN.signed_iff c t).mpr he) (signedHalf_ne hc ht)
  have hv := congrArg F (signedHalf_twice c.val t)
  rw [map_add,signSum,map_sub,map_add,map_sum,map_sum] at hv
  rw [zero_add,signSum,← hv,q_double]
  linarith

theorem sum_deviation (F : Space →ₗ[ℝ] V) (s : Finset Ax) :
    (∑ i ∈ s, q (F (basisVec i))) ≤ s.card + budget F := by
  have hv := Finset.sum_le_sum (s := s) (fun i _ => le_max_left (devDiag F i) 0)
  have hl := hv.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => le_max_right _ _))
  unfold devDiag at hl
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hl
  unfold budget devDiag
  linarith

theorem code_distance (hN : ExactGrid N) (hm : MinSq (N : Set Space) (8/7))
    (hF : LargeImage N F) (hb : budget F < 0.745) : DistanceEight N := by
  intro w hw hn
  let c : code N := ⟨w,hw⟩
  have hs : 3 ≤ (supp w).card := le_trans (by decide) (support_size hN hm c hn)
  have hh := (image_sign hN hF c hn).mean hs
  rw [q_zero,zero_add] at hh
  have ht := hh.trans (sum_deviation F (supp w))
  have hu : (7:ℝ) < (supp w).card := by linarith
  rw [wt_card]
  have hv : 7 < (supp w).card := by exact_mod_cast hu
  omega

end
end Leech24.Frame
