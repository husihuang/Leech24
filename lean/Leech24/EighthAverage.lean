import Leech24.AxisCorrection
import Leech24.RowBound

/-!
# Mean squared length after correcting an eighth lift
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V}

theorem eighth_average (c : Word) {j : ℝ} (hj : (wt c:ℝ) = j) (hp : 0 < j) :
    j*((3+j)/8+1/4) =
      j*q (affinePoint c (1/2-j⁻¹)) + j - 1 := by
  have hh := axis_variance (LinearMap.id : Space →ₗ[ℝ] Space) (eighth c) c hj hp
  have h₁ : ((supp c).card:ℝ) = j := by rw [← hj,wt_card,Int.cast_natCast]
  have h₂ : (∑ i ∈ supp c, q (eighth c+basisVec i)) = j*((5+j)/8) := by
    rw [Finset.sum_congr rfl (eighth_plus c),Finset.sum_const,nsmul_eq_mul,h₁,hj]
  simp only [LinearMap.id_apply,← affinePoint_eq,basis_norm,Finset.sum_const,nsmul_eq_mul,
    mul_one,h₁,bits_norm,hj,inv_mul_cancel₀ hp.ne',h₂] at hh
  linarith only [hh]

theorem equation_B5 (hF : MetricWindow F) (c : Word)
    {j : ℝ} (hj : (wt c:ℝ) = j) (hp : 0 < j) :
    (∑ i ∈ supp c, q (F (eighth c+basisVec i)))/j ≤
      (3+j)/8+1/4+dev F (affinePoint c (1/2-j⁻¹))+1.255/j := by
  have hs := sum_deviation F (supp c)
  rw [show ((supp c).card:ℝ) = j by rw [← hj,wt_card,Int.cast_natCast]] at hs
  have ht := hF.spectral (iv (bits c))
  rw [bits_norm,hj] at ht
  have hm : (0.49:ℝ) ≤ j⁻¹ * q (F (iv (bits c))) := by
    rw [inv_mul_eq_div,le_div_iff₀ hp];exact ht
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',axis_variance F _ c hj hp,
      ← affinePoint_eq,dev]
  linarith only [hs,hF.sum,hm,eighth_average c hj hp]

end
end Leech24.Frame
