import Leech24.RationalInput

/-!
# Nine squarings after reduction to the unit disk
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

def squares (a : Ball) : ℕ → Ball
  | 0 => a
  | k+1 => (squares a k).square

theorem squares_ok (h : a.Has (Complex.exp z)) (n : ℕ) :
    (squares a n).Has (Complex.exp ((2:ℂ)^n*z)) := by
  induction n with
  | zero => simpa [squares] using h
  | succ n ih =>
    rw [squares,pow_succ',mul_assoc,two_mul,Complex.exp_add]
    exact ih.square

def ex (q : Input) :=
  squares (Jet.approx q.num (q.den*512) Ball.seed 1).point 9

theorem ex_ok (hc : q.small 512 = true) : q.ex.Has (Complex.exp q.val) := by
  have he : (q.val/512)*((q.den*512:ℤ):ℂ) = q.num.val := by
    push_cast
    rw [← q.relation]
    ring
  have hn : ‖q.val/512‖ ≤ 1 := by
    have hv := norm_le hc
    rw [norm_div]
    norm_num at hv ⊢
    linarith only [hv]
  have hp := Jet.point_ok he (mul_pos q.den_pos (by norm_num)) hn
  have hh := squares_ok hp 9
  rw [show (2:ℂ)^9*(q.val/512) = q.val by ring] at hh
  exact hh

end Input

end
end Leech24.Enclose
