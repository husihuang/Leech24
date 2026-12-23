import Leech24.FrameLemma

/-!
# A uniform lower support polynomial for the logarithm on [0.49, infinity)
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame

open Real

theorem exp_low {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 51/100) :
    1 ≤ (1-t)*exp (t+4/5*t^2) := by
  have hx := Real.sum_le_exp_of_nonneg (show 0 ≤ t+4/5*t^2 by positivity) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at hx
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-t by linarith))
  have hm (i : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h ht i) (sq_nonneg t)
  linarith only [hm 1,hm 2,hm 3,hm 4,hm 5,hm 6,hm 7,sq_nonneg t]

theorem log_low {x : ℝ} (hx : 49/100 ≤ x) (hu : x ≤ 1) :
    x-1-4/5*(x-1)^2 ≤ log x := by
  have hp : 0 < x := by linarith
  rw [le_log_iff_exp_le hp,show x-1-4/5*(x-1)^2 = -((1-x)+4/5*(1-x)^2) by ring,
    exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  simpa only [sub_sub_cancel] using exp_low (sub_nonneg.mpr hu)
    (show 1-x ≤ 51/100 by linarith)

theorem log_high {z : ℝ} (hz : 1 ≤ z) :
    z^2-1-4/5*(z^2-1)^2 ≤ log (z^2) := by
  have hp : 0 < z := by linarith
  rw [log_pow,Nat.cast_ofNat]
  apply le_trans _ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) zero_le_two)
  apply le_of_mul_le_mul_right _ hp
  have hn := sub_nonneg.mpr hz
  linarith only [inv_mul_cancel₀ hp.ne',sq_nonneg (z-1),pow_nonneg hn 3,
    pow_nonneg hn 4,pow_nonneg hn 5]

theorem log_lower {x : ℝ} (hx : 49/100 ≤ x) : x-1-4/5*(x-1)^2 ≤ log x := by
  rcases le_total x 1 with h|h
  · exact log_low hx h
  have hs : 1 ≤ sqrt x := by simpa using Real.sqrt_le_sqrt h
  simpa only [Real.sq_sqrt (by linarith : 0 ≤ x)] using log_high hs

end
end Leech24.Extraction
