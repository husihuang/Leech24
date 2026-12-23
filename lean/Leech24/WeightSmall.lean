import Leech24.AxisCorrection

/-!
# Exclusion of all short words in the affine code
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {c d : Word}

theorem eighth_weight (hN : ExactGrid N) (h : NoNearest N) (hF : LargeImage N F)
    (hf : frobSq F ≤ (3/4)^2) (hb : budget F ≤ 3/4)
    (hx : ModIn N (signIso d (eighth c))) : 7 ≤ wt c := by
  have ho := Int.odd_iff.mp (eighth_odd hN h hx)
  have hp : 0 ≤ wt c := by rw [wt_card]; omega
  have hu : frobSq (orient F d) ≤ (3/4)^2 := by rwa [orient_frob]
  by_contra! hl
  by_cases ha : signIso d (eighth c) ∈ N
  · have hh := (hF.oriented ha (eighth_ne c)).trans (frob_upper hu _)
    rw [eighth_q] at hh
    have hle : (wt c:ℝ) ≤ 5 := by exact_mod_cast (show wt c ≤ 5 by omega)
    linarith
  have hh : wt c = 1 ∨ wt c = 3 ∨ wt c = 5 := by omega
  rcases hh with he|he|he
  · have hc : 0 < (supp c).card := by rw [wt_card] at he; omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hc
    have ht := (corrected_image hN hF hx ha i hi).trans (frob_upper hu _)
    rw [eighth_plus c i hi,he] at ht
    norm_num at ht
  · have ht := corrected_mean hN hF hf hb hx ha (j := 3) (by exact_mod_cast he) (by norm_num)
    have hr := ht.trans (mul_le_mul_of_nonneg_left (frob_upper hu _) (by norm_num))
    rw [affinePoint_q,he] at hr
    norm_num at hr
  · have ht := corrected_mean hN hF hf hb hx ha (j := 5) (by exact_mod_cast he) (by norm_num)
    have hr := ht.trans (mul_le_mul_of_nonneg_left (frob_upper hu _) (by norm_num))
    rw [affinePoint_q,he] at hr
    norm_num at hr

theorem seventh_direct (hF : LargeImage N F) (hw : wt c = 7)
    (hx : signIso d (eighth c) ∈ N) :
    3/4 ≤ dev (orient F d) (affinePoint c (1/2)) := by
  rw [← eighth_formula,dev,eighth_q,hw]
  have ht := hF.oriented hx (eighth_ne c)
  push_cast
  linarith

theorem seventh_corrected (hN : ExactGrid N) (hF : LargeImage N F)
    (hf : frobSq F ≤ (3/4)^2) (hb : budget F ≤ 3/4) (hw : wt c = 7)
    (hx : ModIn N (signIso d (eighth c))) (hn : signIso d (eighth c) ∉ N) :
    2/7 ≤ dev (orient F d) (affinePoint c (5/14)) := by
  have ht := corrected_mean hN hF hf hb hx hn (j := 7) (by exact_mod_cast hw) (by norm_num)
  rw [show (1:ℝ)/2-(7:ℝ)⁻¹=5/14 by norm_num] at ht
  rw [dev,affinePoint_q,hw]
  push_cast
  linarith

end
end Leech24.Frame
