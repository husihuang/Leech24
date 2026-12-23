import Leech24.BasicSkew
import Leech24.CubicFloor

/-!
# Trace inequalities for a spectral interval, equation (C12)
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Extraction Symmetry Finset
variable {b : OrthonormalBasis Ax ℝ Space} {i : Ax} {d : Ax → ℝ}
variable {n k j : ℕ} {u h A K V G : ℝ}

structure SectionBounds (d : Ax → ℝ) (A K : ℝ) : Prop where
  zero : ∑ i, d i = 0
  bound : caps d
  left : 0 ≤ A
  right : 0 ≤ K
  lo : ∀ i, -A ≤ d i
  hi : ∀ i, d i ≤ K

namespace SectionBounds

theorem negative_mass (hd : ∑ i, d i = 0) :
    ∑ i, negPart (d i) = posMass d := by
  rw [← sub_eq_zero,posMass,← sum_sub_distrib]
  refine Eq.trans (b := ∑ i, -d i) (sum_congr rfl fun i _ => ?_) (by rw [sum_neg_distrib,hd,neg_zero])
  rcases le_total 0 (d i) with h|h
  · rw [negPart,posPart,max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_sub]
  rw [negPart,posPart,max_eq_right h,max_eq_left (neg_nonneg.mpr h),sub_zero]

theorem halves (hb : SectionBounds d A K) :
    negPower d 2 ≤ A*34.6 ∧ posPower d 2 ≤ K*34.6 := by
  have he := hb.bound.mass hb.zero
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left he hb.left)
    rw [← negative_mass hb.zero,negPower,mul_sum]
    exact sum_le_sum fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right
        (max_le (neg_le.mp (hb.lo i)) hb.left) (neg_nn _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hb.right)
  rw [posPower,posMass,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [sq]; exact mul_le_mul_of_nonneg_right (max_le (hb.hi i) hb.right) (pos_nn _)

theorem second (hb : SectionBounds d A K) :
    varD d ≤ 34.6*(K+A)/312 := by
  rw [varD,spec_split _ 2 (by decide)]
  linarith only [hb.halves.1,hb.halves.2]

theorem cubic (hb : SectionBounds d A K) :
    312/(7*34.6)*varD d ^ 2 + (-2*A/7)*varD d ≤ thirdD d := by
  have hh : negPower d 3 ≤ A * negPower d 2 := by
    unfold negPower
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [show (3:ℕ) = 2+1 from rfl,pow_succ']
    exact mul_le_mul_of_nonneg_right (max_le (neg_le.mp (hb.lo i)) hb.left) (sq_nonneg _)
  have hn : 0 ≤ negPower d 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hm := mul_nonneg (show 0 ≤ 2*posPower d 2 + negPower d 2 by
    linarith only [posPower_nn d 2,hn]) (sub_nonneg.mpr hb.halves.1)
  rw [varD,thirdD,spec_split _ 2 (by decide),spec_split _ 3 (by decide)]
  have hl := cubic_lower (hb.bound.mass hb.zero)
  ring_nf at hm hl hh ⊢
  linarith only [hh,hm,hl]

theorem upper (hb : SectionBounds d A K) : thirdD d ≤ K/7*varD d := by
  have hh : specPow d 3 ≤ K*specPow d 2 := by
    unfold specPow
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_right (hb.hi i) (sq_nonneg (d i))]
  unfold thirdD varD
  linarith only [hh]

theorem fourth (hb : SectionBounds d A K) :
    fourthD d ≤ 7*(K-A)*thirdD d + A*K*varD d := by
  have hh : specPow d 4 ≤ (K-A)*specPow d 3 + A*K*specPow d 2 := by
    unfold specPow
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_nonneg (sq_nonneg (d i))
      (mul_nonneg (sub_nonneg.mpr (hb.hi i)) (show 0 ≤ d i + A by linarith only [hb.lo i]))]
  unfold fourthD thirdD varD
  linarith only [hh]

end SectionBounds

end
end Leech24.Rigidity
