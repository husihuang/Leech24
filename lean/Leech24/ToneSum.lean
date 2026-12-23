import Leech24.Mixture
import Leech24.GaussianTail

/-!
# Absolute convergence and the channel comparison for a single term
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

open Frame Laguerre Extraction
open Real (pi exp)
open Complex (I)
namespace Tone
variable {u : Tone}

def phaseFactor (u : Tone) := Complex.exp ((u.phase:ℂ)*I)

def summed (u : Tone) (L : Submodule ℤ Space) :=
  (u.amp:ℝ)*(u.phaseFactor * channel L u.a u.f).re

theorem phase_norm (u : Tone) : ‖u.phaseFactor‖ = 1 := by
  simpa [phaseFactor] using Complex.norm_exp_ofReal_mul_I (u.phase:ℝ)

theorem shift_arg (u : Tone) (x : ℝ) :
    Complex.exp (u.base.arg x) = u.phaseFactor * term u.a u.f x := by
  rw [term,phaseFactor,← Complex.exp_add]
  congr 1
  simp [base,Wave.arg]
  ring

theorem term_norm (u : Tone) (x : ℝ) :
    ‖term u.a u.f x‖ = exp (-((u.a:ℝ)/2)*x) := by
  rw [term,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem base_bound (u : Tone) (x : ℝ) :
    |u.base.eval x| ≤ exp (-((u.a:ℝ)/2)*x) := by
  rw [Wave.eval,shift_arg,← u.term_norm,← one_mul ‖term _ _ _‖,← u.phase_norm,← norm_mul]
  exact Complex.abs_re_le_norm _

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsZLattice ℝ L] in
theorem summed_le (u : Tone) (L : Submodule ℤ Space) (ha : 0 ≤ u.amp) :
    u.summed L ≤ (u.w:ℝ) * amplitude L u.a u.f := by
  unfold summed amplitude
  apply le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by exact_mod_cast ha))
  rw [norm_mul,phase_norm,one_mul,amp_cast,mul_assoc]

theorem hasSum (ha : 0 < (u.a:ℝ)) (L : Submodule ℤ Space)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    HasSum (fun v : L => u.actual (q v.val)) (u.summed L) := by
  have hs : Summable fun v : L => term u.a u.f (q v.val) :=
    (exp_sum L (half_pos ha)).of_norm_bounded fun v => (u.term_norm _).le
  have hh := (Complex.hasSum_re (hs.hasSum.mul_left u.phaseFactor)).mul_left (u.amp:ℝ)
  have he (x : ℝ) : u.actual x = (u.amp:ℝ)*(u.phaseFactor*term u.a u.f x).re := by
    rw [actual,Wave.eval,shift_arg]
  simp only [he]
  exact hh

end Tone
end
end Leech24.Radial
