import Leech24.HornerCert
import Leech24.DensitySign

/-!
# Sign certificates for the preliminary density bound
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
open Code Laguerre Intermediate Extraction Frame

namespace Elementary
def factor : List ℤ := [684436656000,-475508133200,140284906700,-22982920404,2289580341,-142178490,5380080,-113536,1024]

def primal (r : ℤ) (u : List ℤ) :=
  let X := var r
  let T := X.sub (lit 4)
  let R := X.horner factor
  (((lit 4).sub X).mul (R.pow 2)).mul (T.horner u)

def dual (r : ℤ) (v : List ℤ) :=
  let X := var r
  let Y := ((lit 25).mul X).sub (lit 64)
  let R := X.horner factor
  ((((X.sub (lit 4)).mul R).pow 2)).mul (Y.horner v)

def checkP (r : ℤ) (w u : List ℤ) :=
  nonneg u && agree r ((var r).polynomial w) (primal r u)
def checkH (r : ℤ) (w v : List ℤ) :=
  nonneg v && agree r ((var r).polynomial (twist 0 w)) (dual r v)
def check0 (w : List ℤ) : Bool :=
  let a := ((var 0).polynomial w).value
  let b := ((var 0).polynomial (twist 0 w)).value
  decide (0 < b) && decide (1000000*a < 1005699*b)

variable {r : ℤ} {w u v : List ℤ}

theorem primal_sign (h : checkP r w u = true) (x : ℝ) (hx : 4 ≤ x) :
    (blend 0 w).eval (p₀*x) ≤ 0 := by
  rw [checkP,Bool.and_eq_true] at h
  have X := Models.var r
  have T := X.minus (Models.lit r 4)
  have R := X.horner factor
  have hi := (((Models.lit r 4).minus X).times (R.power 2)).times (T.horner u)
  have he := (X.polynomial w).equal hi h.2 x
  norm_num only [Int.cast_ofNat,evalAt] at he
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _))
    (nonneg_series h.1 (sub_nonneg.mpr hx))

theorem dual_sign (h : checkH r w v = true) (x : ℝ) (hx : 2.56 ≤ x) :
    0 ≤ (blend 0 (twist 0 w)).eval (p₀*x) := by
  rw [checkH,Bool.and_eq_true] at h
  have X := Models.var r
  have Y := ((Models.lit r 25).times X).minus (Models.lit r 64)
  have R := X.horner factor
  have hi := (((X.minus (Models.lit r 4)).times R).power 2).times (Y.horner v)
  have he := (X.polynomial (twist 0 w)).equal hi h.2 x
  norm_num only [Int.cast_ofNat,evalAt] at he
  rw [he]
  exact mul_nonneg (sq_nonneg _) (nonneg_series h.1 (by linarith only [hx]))

end Elementary

end
end Leech24.Cert
