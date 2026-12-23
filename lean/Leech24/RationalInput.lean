import Leech24.JetEnclosure

/-!
# Rational complex inputs and scaling
-/
namespace Leech24.Enclose
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Complex (I)
open Cert
variable {x y n d e : ℤ} {z u v : ℂ} {t : ℝ}

variable {p : Z} {a b : Ball} {k m : ℕ}

structure Input where
  x : ℚ
  y : ℚ

namespace Input
variable {q : Input}

def val (q : Input) : ℂ := (q.x:ℂ)+(q.y:ℂ)*I
def num (q : Input) : Z := ⟨q.x.num*q.y.den,q.y.num*q.x.den⟩
def den (q : Input) : ℤ := (q.x.den:ℤ)*q.y.den
def small (q : Input) (n : ℤ) := decide (q.num.size ≤ n*q.den)

theorem den_pos (q : Input) : 0 < q.den := by
  unfold den
  have := q.x.den_pos
  have := q.y.den_pos
  positivity

theorem relation (q : Input) : q.val*q.den = q.num.val := by
  have hx : (q.x.den:ℂ) ≠ 0 := by exact_mod_cast q.x.den_nz
  have hy : (q.y.den:ℂ) ≠ 0 := by exact_mod_cast q.y.den_nz
  have he (p : Z) : p.val = (p.x:ℂ)+(p.y:ℂ)*I := by
    apply Complex.ext <;> simp
  rw [he,val,den,num,Rat.cast_def,Rat.cast_def]
  push_cast
  field_simp

theorem norm_le (hc : q.small n = true) : ‖q.val‖ ≤ (n:ℝ) := by
  rw [small,decide_eq_true_eq] at hc
  apply le_of_mul_le_mul_right _ (Int.cast_pos.mpr q.den_pos : 0 < (q.den:ℝ))
  conv_lhs => rhs; rw [← abs_of_pos (Int.cast_pos.mpr q.den_pos),← Complex.norm_intCast]
  rw [← norm_mul,q.relation]
  exact q.num.bound.trans (by exact_mod_cast hc)

end Input
end
end Leech24.Enclose
