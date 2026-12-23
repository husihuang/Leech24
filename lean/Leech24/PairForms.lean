import Leech24.RationalPair
import Leech24.HomogeneousEval

/-!
# Positivity of the dual and the final primal ray
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
open Laguerre Intermediate
namespace PairData
variable {A : PairData} {w : ℕ} {l : ℚ} {c : List ℚ} {x : ℝ}

def pForm (A : PairData) (r : ℤ) (a : Form) :=
  (Form.eval r a A.p).mul (Form.rat (A.d:ℚ)⁻¹)

def hForm (A : PairData) (r : ℤ) (a : Form) :=
  (Form.eval r a A.h).mul (Form.rat (A.d:ℚ)⁻¹)

theorem left_form (A : PairData) : Form.Realizes A.pForm A.P := by
  intro r a f ha
  apply ((ha.eval A.p).mul (Form.Rep.rat r (A.d:ℚ)⁻¹)).congr
  intro t _
  simp [P,div_eq_mul_inv]

theorem right_form (A : PairData) : Form.Realizes A.hForm A.H := by
  intro r a f ha
  apply ((ha.eval A.h).mul (Form.Rep.rat r (A.d:ℚ)⁻¹)).congr
  intro t _
  simp [H,div_eq_mul_inv]

def checkDual (A : PairData) := Form.intervals (fun r a => Form.eval r a A.h)
def checkPrimal (A : PairData) := Form.intervals (fun r a => (Form.eval r a A.p).neg)

theorem Valid.dual_sign (h : A.Valid) (hc : A.checkDual w l c = true)
    (hx : l ≤ x) : 0 ≤ A.dual.eval (p₀*x) := by
  rw [h.right,H]
  exact div_nonneg (Form.intervals_ok (x := x) (f := fun t => Code.series t A.h) (Form.eval_ok A.h) hc hx) h.cpos.le

theorem Valid.primal_sign (h : A.Valid) (hc : A.checkPrimal w l c = true)
    (hx : l ≤ x) : A.P x ≤ 0 := by
  have he : Form.Realizes (fun r a => (Form.eval r a A.p).neg) (fun t => -Code.series t A.p) :=
    fun ha => (ha.eval A.p).neg
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp (Form.intervals_ok (x := x) (f := fun t => -Code.series t A.p) he hc hx)) h.cpos.le

end PairData

end
end Leech24.Cert
