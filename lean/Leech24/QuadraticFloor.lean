import Leech24.Geometry

/-!
# Three exact tests for a nonnegative quadratic remainder
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Finset
variable {x a b c : ℝ} {s : Bool}

def test₂ (a b c : ℤ) (s : Bool) : Prop :=
  0 < a ∧ (b*b ≤ 4*a*c ∨
    (66*a ≤ 20*b ∧ 0 ≤ 1089*a - 660*b + 400*c) ∨
    (s = true ∧ b ≤ a ∧ 0 ≤ a - 2*b + 4*c))

instance (a b c : ℤ) (s : Bool) : Decidable (test₂ a b c s) := by
  unfold test₂; infer_instance

theorem quad_line (ha : 0 < a) (he : b*b ≤ 4*a*c) (x : ℝ) :
    0 ≤ a*x^2 + b*x + c := by
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [he,sq_nonneg (2*a*x+b)]

theorem quad_left (ha : 0 < a) (hd : 66*a ≤ 20*b) (hc : 0 ≤ 1089*a - 660*b + 400*c)
    (hx : -33/20 ≤ x) : 0 ≤ a*x^2 + b*x + c := by
  linarith only [hc,mul_nonneg ha.le (sq_nonneg (x+33/20)),
    mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hx)]

theorem quad_right (ha : 0 < a) (hd : b ≤ a) (hc : 0 ≤ a - 2*b + 4*c)
    (hx : x ≤ -1/2) : 0 ≤ a*x^2 + b*x + c := by
  linarith only [hc,mul_nonneg ha.le (sq_nonneg (x+1/2)),
    mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hx)]

theorem test₂.sound {a b c : ℤ} (h : test₂ a b c s)
    (hl : -33/20 ≤ x) (hu : s = true → x ≤ -1/2) :
    0 ≤ (a:ℝ)*x^2 + b*x + c := by
  obtain ⟨ha,h⟩ := h
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  rcases h with he|⟨hd,hc⟩|⟨hs,hd,hc⟩
  · exact quad_line hp (by exact_mod_cast he) x
  · exact quad_left hp (by exact_mod_cast hd) (by exact_mod_cast hc) hl
  exact quad_right hp (by exact_mod_cast hd) (by exact_mod_cast hc) (hu hs)

end
end Leech24.Cycles
