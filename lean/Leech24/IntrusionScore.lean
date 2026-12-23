import Leech24.IntrusionParameters

/-!
# The two scalar comparisons for the strict single-point inequality
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

def score (s l p : ℝ) := (1+delta s)*l - lossQ s*p^2 - 2*tilt s*p

namespace Small

theorem base_score (h : Small s) : score s 2 (mass s) = margin s := by
  unfold score mass margin tilt lossQ delta
  have := h.gap
  field_simp
  ring

theorem near_score (h : Small s) (hl : 2 ≤ l) (hp : -4 ≤ p) (ht : p ≤ 4)
    (hu : p ≤ l/2-1+mass s) : margin s ≤ score s l p := by
  let C := lossQ s*(p+mass s) + 2*tilt s
  have hc : 0 ≤ C := by
    unfold C
    linarith only [mul_nonneg h.loss_bounds.1.le
      (show 0 ≤ p+mass s+4 by linarith only [hp,h.mass_range.1]),h.tilt_bounds.1,
      h.loss_bounds.1]
  have hb : C ≤ 2*(1+delta s) := by
    have hh := mul_le_mul_of_nonneg_left
      (show p+mass s ≤ 5 by linarith only [ht,h.mass_range.2]) h.loss_bounds.1.le
    unfold C delta
    linarith only [hh,h.loss_bounds.2,h.tilt_bounds.2,sq_nonneg s]
  rw [← h.base_score]
  have ha := mul_le_mul_of_nonneg_right hu hc
  have hh := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl)
  unfold C at ha hh
  unfold score
  linarith only [ha,hh]

theorem far_score (h : Small s) (hl : 4 ≤ l) (hu : p ≤ l) :
    margin s ≤ axial s*l - 2*tilt s*p := by
  have hv : 0.7 ≤ axial s - 2*tilt s := by linarith only [h.axial_low,h.tilt_bounds.2]
  linarith only [mul_le_mul_of_nonneg_right hv (by linarith only [hl] : 0 ≤ l),hl,
    mul_le_mul_of_nonneg_left hu h.tilt_pos.le,h.excess.2]

theorem polynomial (h : Small s) :
    0.35*s^2 < (1-s)*axial s - (1+s)*(axial s-tilt s)^2 := by
  have hn := h.pos.le
  have hh : 0.35 < 1-5*s-s^2+7*s^3+s^4-13*s^5-7*s^6-s^7 := by
    linarith only [h.le,pow_le_pow_left₀ hn h.le 2,pow_nonneg hn 3,pow_nonneg hn 4,
      pow_le_pow_left₀ hn h.le 5,pow_le_pow_left₀ hn h.le 6,pow_le_pow_left₀ hn h.le 7]
  unfold axial tilt
  linarith only [mul_lt_mul_of_pos_left hh (pow_pos h.pos 2)]

theorem target (h : Small s) : targetSq s < 2 := by
  rw [targetSq,div_lt_iff₀ h.axial_pos]
  apply lt_of_mul_lt_mul_right _ h.gap.le
  linarith only [congrArg (fun y => y*(axial s-tilt s)^2) h.length_id,h.polynomial,
    sq_nonneg s]

end Small

end
end Leech24.Intrusion
