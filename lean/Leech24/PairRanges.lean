import Leech24.PairForms

/-!
# A unified verifier for all Laguerre data and both exterior rays
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
open Laguerre Intermediate
namespace PairData
variable {A : PairData} {m : ℤ} {l b : ℚ} {w : ℕ} {lp lh : List ℚ} {x : ℝ}

def tail (A : PairData) (m : ℤ) (r : ℤ) (a : Form) :=
  (Form.add r (Form.eval r a A.p) (Form.lit (m*A.d))).neg

def testAll (A : PairData) (w : ℕ) (l b : ℚ) (m : ℤ) (lp lh : List ℚ) :=
  A.checks w && A.checkDual w b lh && Form.intervals (A.tail m) w l lp

structure Good (A : PairData) (l b : ℚ) (m : ℤ) : Prop extends Valid A where
  lower : ∀ x : ℝ, b ≤ x → 0 ≤ A.dual.eval (p₀*x)
  upper : ∀ x : ℝ, l ≤ x → A.P x ≤ -(m:ℝ)

theorem good_of_test (hc : A.testAll w l b m lp lh = true) : A.Good l b m := by
  rw [testAll,Bool.and_eq_true,Bool.and_eq_true] at hc
  have hv := verified hc.1.1
  refine ⟨hv,fun x hx => hv.dual_sign hc.1.2 hx,?_⟩
  intro x hx
  have he : Form.Realizes (A.tail m) (fun t => -(Code.series t A.p + ((m*A.d:ℤ):ℝ))) :=
    fun ha => ((ha.eval A.p).add (Form.Rep.lit _ _)).neg
  have hh := Form.intervals_ok (x := x) (f := fun t => -(Code.series t A.p + ((m*A.d:ℤ):ℝ))) he hc.2 hx
  rw [Int.cast_mul] at hh
  rw [P,div_le_iff₀ hv.cpos]
  linarith only [hh]

end PairData

end
end Leech24.Cert
