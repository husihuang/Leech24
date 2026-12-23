import Leech24.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Rational lower bound for the logarithmic term in Appendix A.2.3

Differentiating the difference yields a positive quadratic times the
cube of the argument, divided by positive factors. This proves the
bound on its entire domain and includes the removable case at zero.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace LogBounds
open Set Real

variable {f f' : ℝ → ℝ} {x y : ℝ}

theorem increasing (h : x ≤ y) (hf : ∀ t ∈ Icc x y, HasDerivAt f (f' t) t)
    (hs : ∀ t ∈ Icc x y, 0 ≤ f' t) : f x ≤ f y := by
  have hm : MonotoneOn f (Icc x y) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hs t (interior_subset ht))
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem decreasing (h : x ≤ y) (hf : ∀ t ∈ Icc x y, HasDerivAt f (f' t) t)
    (hs : ∀ t ∈ Icc x y, f' t ≤ 0) : f y ≤ f x := by
  have hn := increasing h (f := fun t => -f t) (f' := fun t => -f' t)
    (fun t ht => (hf t ht).neg) (fun t ht => neg_nonneg.mpr (hs t ht))
  exact neg_le_neg_iff.mp hn

def quadWeight (t : ℝ) := 3/(8*(3+t)) + 27/(8*(9+7*t))
def correction (t : ℝ) := t-log (1+t)-t^2*quadWeight t

def slope (t : ℝ) := t^3 * (216+144*t+56*t^2) /
  (8*(1+t)*(3+t)^2*(9+7*t)^2)

theorem correction_deriv (hx : -1 < x) : HasDerivAt correction (slope x) x := by
  have hp : 0 < 1+x := by linarith
  have h₁ : 0 < 3+x := by linarith
  have h₂ : 0 < 9+7*x := by linarith
  have hd := hasDerivAt_id' x
  have hlog := (hd.const_add 1).log hp.ne'
  have hq₁ := (hasDerivAt_const x (3 : ℝ)).div
    ((hd.const_add 3).const_mul 8) (by change 8*(3+x) ≠ 0; positivity)
  have hq₂ := (hasDerivAt_const x (27 : ℝ)).div
    (((hd.const_mul 7).const_add 9).const_mul 8) (by change 8*(9+7*x) ≠ 0; positivity)
  convert (hd.sub hlog).sub ((hd.pow 2).mul (hq₁.add hq₂)) using 1
  unfold slope
  simp only [Pi.pow_apply,Pi.add_apply,Pi.div_apply,Nat.cast_ofNat]
  generalize h3 : 9+7*x = d at *
  field_simp
  rw [← h3]
  ring

theorem correction_nonneg (hx : -1 < x) : 0 ≤ correction x := by
  have h₀ : correction 0 = 0 := by simp [correction]
  have hq (t : ℝ) : 0 < 216+144*t+56*t^2 := by nlinarith [sq_nonneg (7*t+9)]
  rcases le_total 0 x with h | h
  · rw [← h₀]
    refine increasing h (f' := slope) (fun t ht => correction_deriv (by linarith [ht.1])) ?_
    intro t ht
    have h₁ := ht.1
    have hp := hq t
    unfold slope
    positivity
  · rw [← h₀]
    refine decreasing h (f' := slope) (fun t ht => correction_deriv (by linarith [ht.1])) ?_
    intro t ht
    have h₁ : 0 < 1+t := by linarith [ht.1]
    have h₂ : t^3 ≤ 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg ht.2 (sq_nonneg t)]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h₂ (hq t).le)
      (by positivity)

theorem quad_lower (hx : -1 < x) : x^2*quadWeight x ≤ x-log (1+x) :=
  sub_nonneg.mp (correction_nonneg hx)

end LogBounds

end
end Leech24.Angle
