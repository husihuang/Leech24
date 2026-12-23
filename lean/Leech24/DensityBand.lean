import Leech24.ExtraCost
import Leech24.PairRanges

/-!
# A certified density inequality on one radial band
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d t : ℝ} {s : Bool}

namespace Band
variable {B : Band} {p : Plan}

open Cert Enclose Intermediate

variable {A : PairData} {w : ℕ}

def charge (B : Band) (p : Plan) (A : PairData) (t : ℝ) :=
  B.den t * A.P (B.x t) + B.surcharge p t

def chargeForm (B : Band) (p : Plan) (A : PairData) (r : ℤ) (z : Form) :=
  Form.add r ((B.denForm r z).mul (A.pForm r (B.lengthForm r z))) (B.extra p r z)

theorem charge_ok (B : Band) (p : Plan) (A : PairData) :
    Form.Realizes (B.chargeForm p A) (B.charge p A) :=
  fun h => ((B.den_ok h).mul (A.left_form (B.length_ok h))).add (B.extra_ok p h)

theorem charge_cont (B : Band) (p : Plan) (A : PairData) : Continuous (B.charge p A) :=
  (B.cont_den.mul (((Jet.series_continuous A.p).comp B.cont_x).div_const _)).add (B.extra_cont p)

def densityCheck (p : Plan) (A : PairData) (w : ℕ) (B : Band) :=
  B.bounds p && Form.unitTest (fun r z => (B.chargeForm p A r z).neg) w

def Formula (p : Plan) (A : PairData) (s : Bool) (d : ℝ) :=
  A.P (axis s d)*Real.exp (-(p₀*axis s d)) + p.side s d ≤ 0

theorem density_ok (hp : p.Valid) (hc : densityCheck p A w B = true)
    (hn : 0 ≤ d) (hb : InBand p.gap B.a B.b d) :
    Formula p A B.s d := by
  rw [densityCheck,Bool.and_eq_true] at hc
  have hv := hc.1
  rw [bounds,Bool.and_eq_true] at hv
  have ha := (guard_iff.mp hv.1).1
  obtain ⟨t,ht,hd⟩ := covers hb.lo hb.hi ha B.s
  change B.dist t = d at hd
  subst d
  have hh := upper_cost hp hc.1 hn hb ht
  have he : Form.Realizes (fun r z => (B.chargeForm p A r z).neg) (fun t => -B.charge p A t) :=
    fun hz => (B.charge_ok p A hz).neg
  have hn' := Form.on_unit he (B.charge_cont p A).neg hc.2 ht
  rw [charge] at hn'
  change A.P (B.x t)*Real.exp (-(p₀*B.x t)) + _ ≤ 0
  rw [Real.exp_neg,← div_eq_mul_inv]
  suffices hw : A.P (B.x t) / Real.exp (p₀*B.x t) ≤ -p.side B.s (B.dist t) by linarith only [hw]
  rw [div_le_iff₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_left _ hh.1
  linarith only [hn',hh.2]

end Band

end
end Leech24.Radial
