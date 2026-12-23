import Leech24.ShellSeries

/-!
# Recovering a Fourier coefficient on the line of real part one half
-/
namespace Leech24.HarmonicTheta
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Gaussian Coordinates Cover
open Real (pi)
open Complex (I)

open MeasureTheory

def line (t : ℝ) : ℂ := 1/2 - t*I

@[simp] theorem line_re (t : ℝ) : (line t).re = 1/2 := by simp [line]

theorem ratio_line (t : ℝ) : ratio (line t) = phase t := by
  rw [ratio,phase,line]
  congr 1
  ring

theorem wave_integral (k : ℤ) :
    (∫ t in (-1/2:ℝ)..(1/2), phase (k*t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · norm_num [hk]
  rw [if_neg hk]
  let a : ℂ := k * (2*pi*I)
  have hn : a ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk)
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  have he : (fun t : ℝ => phase (k*t)) = fun t : ℝ => Complex.exp (t*a) := by
    ext1 t
    rw [phase]
    congr 1; unfold a; push_cast; ring
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (s*a)/a) (Complex.exp (t*a)) t := by
    simpa only [Complex.ofReal_one,one_mul,mul_div_cancel_right₀ _ hn] using
      ((((hasDerivAt_id' t).ofReal_comp).mul_const a).cexp.div_const a)
  have hv : phase (k*(1/2:ℝ)) = phase (k*(-1/2:ℝ)) :=
    phase_period ⟨k,by ring⟩
  have hi := congrFun he (1/2)
  have hj := congrFun he (-1/2)
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  change Complex.exp ((↑(1/2:ℝ))*a) / a - Complex.exp ((↑(-1/2:ℝ))*a) / a = 0
  exact sub_eq_zero.mpr (congrArg (fun z : ℂ => z/a) (hi.symm.trans (hv.trans hj)))

def sample (f : ℕ → ℂ) (t : ℝ) := ∑' k, f k * phase t ^ k

theorem project (f : ℕ → ℂ) (hf : Summable f) (m : ℕ) :
    (∫ t in (-1/2:ℝ)..(1/2), sample f t * phase (-(m:ℝ)*t)) = f m := by
  let g (k : ℕ) (t : ℝ) := f k * phase (((k:ℤ)-m:ℤ)*t)
  have hh (k : ℕ) (t : ℝ) : g k t = f k * phase t ^ k * phase (-(m:ℝ)*t) := by
    unfold g phase
    rw [← Complex.exp_nat_mul,mul_assoc (f k),← Complex.exp_add]
    congr 2; push_cast; ring
  have hsum (t : ℝ) : HasSum (fun k => g k t) (sample f t * phase (-(m:ℝ)*t)) := by
    have ht : Summable (fun k => f k * phase t ^ k) :=
      hf.norm.of_norm_bounded fun k => by simp
    exact (ht.hasSum.mul_right _).congr_fun (fun k => hh k t)
  have hint : HasSum (fun k => ∫ t in (-1/2:ℝ)..(1/2), g k t)
      (∫ t in (-1/2:ℝ)..(1/2), sample f t * phase (-(m:ℝ)*t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => ‖f k‖) (fun k => Continuous.aestronglyMeasurable ?_)
      (fun k => ae_of_all _ fun t _ => ?_) (ae_of_all _ fun t _ => hf.norm)
      (intervalIntegrable_const (by finiteness)) (ae_of_all _ fun t _ => hsum t)
    · unfold g phase; fun_prop
    simp [g]
  have hval (k : ℕ) : (∫ t in (-1/2:ℝ)..(1/2), g k t) = if k = m then f m else 0 := by
    unfold g
    rw [intervalIntegral.integral_const_mul,wave_integral]
    by_cases he : k = m <;> simp [sub_eq_zero,he]
  rw [← hint.tsum_eq,tsum_congr hval,tsum_ite_eq]

end
end Leech24.HarmonicTheta
