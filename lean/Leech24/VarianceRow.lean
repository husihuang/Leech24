import Leech24.GramTrace

/-!
# A convex upper bound for every row of Table 2
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {r d U T : ℝ}
variable {B α : ℝ}

def envelope (d U α T : ℝ) := 12*varianceBound d U T + α*T^2

theorem interpolate (hα : 11/24 ≤ α) (hd : 0 ≤ d) (hU : 0 ≤ U)
    (h₁ : envelope d U α (20*d) ≤ B) (h₂ : envelope d U α U ≤ B)
    (hl : 20*d ≤ T) (hu : T ≤ U) : envelope d U α T ≤ B := by
  rcases hl.eq_or_lt with h|h
  · rwa [← h]
  let C := 12/23 + α - 12*(13/10)/(23+U+d)
  have hc : 0 ≤ C := by
    unfold C
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith only [hα,mul_nonneg (by linarith only [hα] : 0 ≤ 12/23+α) (add_nonneg hU hd)]
  have hm := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hl)) (sub_nonneg.mpr hu)
  have hi : (U-T)*envelope d U α (20*d) + (T-20*d)*envelope d U α U =
      (U-20*d)*(envelope d U α T + C*(T-20*d)*(U-T)) := by
    unfold envelope varianceBound C; ring
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (lt_of_lt_of_le h hu))
  linarith only [hi,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hl),
    mul_nonneg (sub_nonneg.mpr (hl.trans hu)) hm]

theorem Prepared.row (a : Prepared f t s)
    (hd : s ≤ d) (hd' : d ≤ 1/100) (hu : tr t ≤ U)
    (hα : 11/24 ≤ α) (hα' : α ≤ 1/2) (hb : 54*d ≤ B)
    (h₁ : envelope d U α (20*d) ≤ B) (h₂ : envelope d U α U ≤ B) :
    12*sqs t + α*(tr t)^2 ≤ B := by
  rcases le_total (tr t) (20*d) with hl|hl
  · have hh := a.small_cost (by linarith only [hl,hd'])
    unfold costBound at hh
    linarith only [a.trace_pos,hh,hl,hb,mul_le_mul_of_nonneg_right hα' (sq_nonneg (tr t))]
  have hh := interpolate hα (a.pos.trans hd) (a.trace_pos.trans hu) h₁ h₂ hl hu
  unfold envelope at hh
  linarith only [hh,a.var_bound hd hd' hu]

end
end Leech24.Extraction
