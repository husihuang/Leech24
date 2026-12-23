import Leech24.ExponentialJet

/-!
# Rational upper and lower bounds for the real part at a point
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
variable {q : Input}

def lower (q : Input) : ℚ := ((q.ex.center.x:ℚ)-q.ex.err)/scale
def upper (q : Input) : ℚ := ((q.ex.center.x:ℚ)+q.ex.err)/scale

theorem encloses (hc : q.small 512 = true) :
    (q.lower:ℝ) ≤ (Complex.exp q.val).re ∧ (Complex.exp q.val).re ≤ (q.upper:ℝ) := by
  have he := abs_le.mp (point_re hc)
  simp only [lower,upper,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_intCast]
  rw [div_le_iff₀ real_scale,le_div_iff₀ real_scale]
  constructor <;> linarith only [he.1,he.2]

def real (x : ℚ) : Input := ⟨x,0⟩

theorem real_exp (x : ℚ) : (Complex.exp (real x).val).re = Real.exp x := by
  simp [real,val]
  rw [← Complex.ofReal_re (Real.exp _),Complex.ofReal_exp,Complex.ofReal_ratCast]

theorem real_bounds {x : ℚ} (h : (real x).small 512 = true) :
    ((real x).lower:ℝ) ≤ Real.exp x ∧ Real.exp x ≤ ((real x).upper:ℝ) := by
  rw [← real_exp]
  exact encloses h

end Input
end
end Leech24.Enclose
