import Leech24.ExponentialPoint

/-!
# Real projections of the exponential on a rational interval
-/
namespace Leech24.Enclose
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Complex (I)
open Cert
variable {x y n d e : ℤ} {z u v : ℂ} {t : ℝ}

variable {p : Z} {a b : Ball} {k m : ℕ}

namespace Input
variable {q s : Input}

def jet (q s : Input) : Jet := Jet.approx s.num s.den q.ex 4

def exactRe (q s : Input) (t : ℝ) := (Complex.exp (q.val+s.val*t)).re
def valid (q s : Input) := q.small 512 && s.small 4

theorem jet_ok (hc : q.valid s = true) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |(scale:ℝ) * q.exactRe s t - Code.series t (q.jet s).re| ≤ ((q.jet s).err:ℝ) := by
  rw [valid,Bool.and_eq_true] at hc
  have hn : ‖(t:ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg ht.1] using ht.2
  have he := Jet.approx_ok (ex_ok hc.1) s.relation s.den_pos (norm_le hc.2) (by decide) hn
  rw [← Complex.exp_add] at he
  have hr := (Complex.abs_re_le_norm _).trans he
  simpa only [Complex.sub_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    zero_mul,sub_zero] using hr

theorem point_re (hc : q.small 512 = true) :
    |(scale:ℝ) * (Complex.exp q.val).re - (q.ex.center.x:ℝ)| ≤ (q.ex.err:ℝ) := by
  have hr := (Complex.abs_re_le_norm _).trans (show ‖(scale:ℂ)*Complex.exp q.val - q.ex.center.val‖ ≤ (q.ex.err:ℝ) from
    ex_ok hc)
  simpa only [Complex.sub_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    zero_mul,sub_zero,Z.re] using hr

end Input

end
end Leech24.Enclose
