import Leech24.BandJet

/-!
# Frequency, phase and scale of a Gaussian summand
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

structure Tone where
  a : ℚ
  f : ℚ
  phase : ℚ
  w : ℚ

namespace Tone
variable {u : Tone}

def amp (u : Tone) := u.w*(u.a/(2*Band.rate))^12
def base (u : Tone) : Wave := ⟨-u.a/2,u.f/2,u.phase⟩
def shifted (u : Tone) : Wave := ⟨Band.rate-u.a/2,u.f/2,u.phase⟩
def actual (u : Tone) (x : ℝ) := (u.amp:ℝ)*u.base.eval x
def lower (u : Tone) (B : Band) (t : ℝ) := (u.amp:ℝ)*(B.waveJet u.shifted).value false t
def ok (u : Tone) (B : Band) :=
  decide (0 ≤ u.amp) && B.waveValid u.shifted

theorem amp_cast (u : Tone) : (u.amp:ℝ) = (u.w:ℝ)*((u.a:ℝ)/(2*p₀))^12 := by
  simp [amp,Band.cast_rate]

theorem shift (u : Tone) (x : ℝ) :
    u.shifted.eval x = Real.exp (p₀*x) * u.base.eval x := by
  have he : u.shifted.arg x = (↑(p₀*x):ℂ) + u.base.arg x := by
    simp [shifted,Wave.arg,base,← Band.cast_rate]
    ring
  rw [Wave.eval,he,Complex.exp_add,← Complex.ofReal_exp,Complex.re_ofReal_mul,Wave.eval]

theorem lower_ok (hc : u.ok B = true) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    u.lower B t ≤ Real.exp (p₀*B.x t) * u.actual (B.x t) := by
  rw [ok,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [lower,actual,mul_left_comm,← shift]
  exact mul_le_mul_of_nonneg_left (Band.wave_ok hc.2 ht).1 (by exact_mod_cast hc.1)

end Tone
end
end Leech24.Radial
