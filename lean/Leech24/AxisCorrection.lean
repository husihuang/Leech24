import Leech24.EighthMetric

/-!
# Averaging the actual admissible lifts after a single coordinate correction
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {c d : Word}

theorem axis_variance (F : Space →ₗ[ℝ] V) (x : Space) (c : Word)
    {j : ℝ} (hj : (wt c:ℝ) = j) (hp : 0 < j) :
    (∑ i ∈ supp c, q (F (x+basisVec i))) =
      j * q (F (x + j⁻¹ • iv (bits c))) +
      (∑ i ∈ supp c, q (F (basisVec i))) - j⁻¹ * q (F (iv (bits c))) := by
  have hc : ((supp c).card:ℝ) = j := by rw [← hj,wt_card,Int.cast_natCast]
  simp only [map_add,map_smul,q_add,real_inner_smul_right,q_smul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← inner_sum,← map_sum,sum_axes,Finset.sum_const,nsmul_eq_mul,hc]
  field_simp
  ring

theorem axis_mean (hf : frobSq F ≤ (3/4)^2) (hb : budget F ≤ 3/4)
    (x : Space) (c : Word) (hl : ∀ i ∈ supp c, 2 ≤ q (F (x+basisVec i)))
    {j : ℝ} (hj : (wt c:ℝ) = j) (hp : 0 < j) :
    j - 1/2 ≤ j * q (F (x + j⁻¹ • iv (bits c))) := by
  have hc : ((supp c).card:ℝ) = j := by rw [← hj,wt_card,Int.cast_natCast]
  have h := Finset.sum_le_sum hl
  rw [Finset.sum_const,nsmul_eq_mul,hc,axis_variance F x c hj hp] at h
  have hs := sum_deviation F (supp c)
  rw [hc] at hs
  have he := frob_lower hf (iv (bits c))
  rw [bits_norm,hj] at he
  have hv : (1:ℝ)/4 ≤ j⁻¹ * q (F (iv (bits c))) := by
    rw [inv_mul_eq_div,le_div_iff₀ hp]; exact he
  linarith

theorem LargeImage.oriented (hF : LargeImage N F) {x : Space}
    (hx : signIso d x ∈ N) (hn : x ≠ 0) : 2 ≤ q (orient F d x) :=
  hF _ hx ((map_ne_zero_iff _ (signIso d).injective).mpr hn)

theorem corrected_image (hN : ExactGrid N) (hF : LargeImage N F)
    (hx : ModIn N (signIso d (eighth c))) (hn : signIso d (eighth c) ∉ N)
    (i : Ax) (hi : i ∈ supp c) : 2 ≤ q (orient F d (eighth c + basisVec i)) :=
  hF.oriented (hx.plus_axis hN hn i) (eighth_plus_ne c i hi)

theorem corrected_mean (hN : ExactGrid N) (hF : LargeImage N F)
    (hf : frobSq F ≤ (3/4)^2) (hb : budget F ≤ 3/4)
    (hx : ModIn N (signIso d (eighth c))) (hn : signIso d (eighth c) ∉ N)
    {j : ℝ} (hj : (wt c:ℝ) = j) (hp : 0 < j) :
    j - 1/2 ≤ j * q (orient F d (affinePoint c (1/2-j⁻¹))) := by
  rw [affinePoint_eq]
  exact axis_mean (by rw [orient_frob]; exact hf) (by rw [orient_budget]; exact hb)
    _ _ (corrected_image hN hF hx hn) hj hp

end
end Leech24.Frame
