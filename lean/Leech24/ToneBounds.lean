import Leech24.ToneSum
import Leech24.InputBounds

/-!
# The contribution at zero and the absolute tail of a frequency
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

def arg0 (u : Tone) : Input := ⟨0,u.phase⟩
def cutExp (u : Tone) : ℚ := -48*(u.a/2-1/4)
def offset (u : Tone) := u.amp*u.arg0.lower
def tail (u : Tone) := u.amp*(Input.real u.cutExp).upper

def good (u : Tone) :=
  decide (1/2 < u.a) && decide (0 < u.w) &&
    u.arg0.small 512 && (Input.real u.cutExp).small 512

structure Valid (u : Tone) : Prop where
  a : 1/2 < (u.a:ℝ)
  pos : 0 < (u.w:ℝ)
  phase : u.arg0.small 512 = true
  endpt : (Input.real u.cutExp).small 512 = true

theorem verified (hc : u.good = true) : u.Valid := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨by simpa using (Rat.cast_lt (K := ℝ)).mpr hc.1.1.1,
    by exact_mod_cast hc.1.1.2,hc.1.2,hc.2⟩

theorem Valid.freq (h : u.Valid) : 0 < (u.a:ℝ) := by linarith [h.a]

theorem Valid.amplitude (h : u.Valid) : 0 < (u.amp:ℝ) := by
  rw [amp_cast]
  exact mul_pos h.pos (pow_pos (div_pos h.freq (mul_pos (by norm_num) p₀_pos)) _)

theorem Valid.offset (h : u.Valid) : (u.offset:ℝ) ≤ u.actual 0 := by
  have he : u.base.arg 0 = u.arg0.val := by simp [base,Wave.arg,arg0,Input.val]
  rw [actual,Wave.eval,he,Tone.offset,Rat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Input.encloses h.phase).1 h.amplitude.le

theorem Valid.tail_pos (h : u.Valid) : 0 ≤ (u.tail:ℝ) := by
  rw [tail,Rat.cast_mul]
  exact mul_nonneg h.amplitude.le ((Real.exp_pos _).le.trans (Input.real_bounds h.endpt).2)

theorem Valid.tail_le (h : u.Valid) (hx : 48 ≤ x) :
    |u.actual x| ≤ (u.tail:ℝ) * exp (-(1/4)*x) := by
  have he : -((u.a:ℝ)/2)*x ≤ (u.cutExp:ℝ) + -(1/4)*x := by
    norm_num [cutExp]
    nlinarith [h.a]
  have hu := (u.base_bound x).trans (Real.exp_le_exp.mpr he)
  rw [Real.exp_add] at hu
  rw [actual,abs_mul,abs_of_pos h.amplitude,tail,Rat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_right (Input.real_bounds h.endpt).2 (Real.exp_pos _).le)) h.amplitude.le

end Tone
end
end Leech24.Radial
