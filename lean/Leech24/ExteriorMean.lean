import Leech24.ExteriorSigns

/-!
# Parity-constrained bounds for the exterior contribution
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {w a : Word} {s : Finset Ax}
  {m : ℤ} {y : V} {i j : Ax}

theorem outer_pair (hN : ExactGrid N) (hF : LargeImage N F)
    (hne : i ≠ j) (m : ℤ) :
    q (if 2 ∣ m then outerVec F i + outerVec F j else outerVec F i - outerVec F j) ≤
      8 + 8*(extra F i + extra F j) := by
  have ht := off_diag hN hF hne
  have ha := le_abs_self ⟪F (basisVec i),F (basisVec j)⟫
  have hb := neg_le_abs ⟪F (basisVec i),F (basisVec j)⟫
  unfold outerVec
  split
  · rw [← smul_add,q_smul,q_add]; linarith [diag_le F i,diag_le F j]
  · rw [← smul_sub,q_smul,q_sub]; linarith [diag_le F i,diag_le F j]

theorem outer_many (F : Space →ₗ[ℝ] V) (s : Finset Ax) :
    ∑ i ∈ s, q (outerVec F i) ≤ 4*(s.card+cost F s) := by
  simp only [outerVec,q_smul,← Finset.mul_sum]
  linarith [sum_diag F s]

theorem SignLower.single (h : SignLower (outerVec F) {i} y m 32) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ 32 ≤ q (y + (2*r) • F (basisVec i)) := by
  by_cases he : 2 ∣ m
  · have hh := h ∅ (Finset.empty_subset _) (by simpa using he)
    exact ⟨-1,Or.inr rfl,by simpa [signSum,outerVec] using hh⟩
  · have hh := h {i} (Finset.Subset.refl _) (by simp; omega)
    simp only [signSum,Finset.sum_singleton,outerVec] at hh
    refine ⟨1,Or.inl rfl,?_⟩
    convert hh using 2
    module

def exteriorCost (m : ℕ) : ℝ := if m = 2 then 8 else 4

theorem SignLower.multiple (hN : ExactGrid N) (hF : LargeImage N F)
    (h : SignLower (outerVec F) s y m 32) (hs : 2 ≤ s.card) :
    32 ≤ q y + 4*s.card + exteriorCost s.card * cost F s := by
  by_cases he : s.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp he
    have hu := (h.pair hij).trans (add_le_add le_rfl (outer_pair hN hF hij m))
    rw [Finset.card_pair hij,cost,Finset.sum_pair hij,exteriorCost,if_pos rfl]
    push_cast
    linarith
  · have hu := (h.mean (by omega)).trans (add_le_add le_rfl (outer_many F s))
    rw [exteriorCost,if_neg he]
    linarith

theorem exterior_mean (hw : BlockWord N w) (hF : LargeImage N F)
    (ha : ModIn N (basePoint w a)) (hs : 2 ≤ (exterior w a).card) :
    32 ≤ q (F (stripe (supp w) a)) + 4*(exterior w a).card +
      exteriorCost (exterior w a).card * cost F (exterior w a) := by
  obtain ⟨_,hm⟩ := exterior_signs hw hF ha
  exact hm.multiple hw.exact_grid hF hs

end
end Leech24.Frame
