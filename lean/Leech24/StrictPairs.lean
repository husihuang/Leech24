import Leech24.PairRanges

/-!
# Strict signs on the complete primal and dual rays
-/
namespace Leech24.Cert.PairData
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Polynomial Laguerre Intermediate
variable {A : PairData} {m : ℤ} {l b : ℚ} {w : ℕ} {lp lh : List ℚ}

/-- In the integer numerator subtract one before testing nonnegativity.
The denominators are positive, so this certifies strict signs including
the breakpoint at the start of the ray. -/
def strictTest (A : PairData) (w : ℕ) (l b : ℚ) (m : ℤ) (lp lh : List ℚ) :=
  Form.intervals (fun r a => Form.add r (Form.eval r a A.h) (Form.lit (-1))) w b lh &&
  Form.intervals (fun r a => (Form.add r (Form.eval r a A.p) (Form.lit (m*A.d+1))).neg) w l lp

structure Strict (A : PairData) (l b : ℚ) (m : ℤ) : Prop where
  dual_pos : ∀ x : ℝ, b ≤ x → 0 < A.dual.eval (p₀*x)
  primal_lt : ∀ x : ℝ, l ≤ x → A.P x < -(m:ℝ)

theorem strict_of_test (hv : A.Valid) (hc : A.strictTest w l b m lp lh = true) :
    A.Strict l b m := by
  rw [strictTest,Bool.and_eq_true] at hc
  constructor
  · intro x hx
    have he : Form.Realizes (fun r a => Form.add r (Form.eval r a A.h) (Form.lit (-1)))
        (fun t => Code.series t A.h + ((-1:ℤ):ℝ)) :=
      fun ha => (ha.eval A.h).add (Form.Rep.lit _ _)
    have hh := Form.intervals_ok (x := x) (f := fun t => Code.series t A.h + ((-1:ℤ):ℝ))
      he hc.1 hx
    rw [hv.right,H]
    apply div_pos _ hv.cpos
    norm_num at hh
    linarith only [hh]
  intro x hx
  have he : Form.Realizes
      (fun r a => (Form.add r (Form.eval r a A.p) (Form.lit (m*A.d+1))).neg)
      (fun t => -(Code.series t A.p+((m*A.d+1:ℤ):ℝ))) :=
    fun ha => ((ha.eval A.p).add (Form.Rep.lit _ _)).neg
  have hh := Form.intervals_ok (x := x)
    (f := fun t => -(Code.series t A.p+((m*A.d+1:ℤ):ℝ))) he hc.2 hx
  rw [Int.cast_add,Int.cast_mul,Int.cast_one] at hh
  rw [P,div_lt_iff₀ hv.cpos]
  linarith only [hh]

end
end Leech24.Cert.PairData
