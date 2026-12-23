import Leech24.FitPi

/-!
# Polynomial forms for the two directional tests
-/
namespace Leech24.QuadraticFit
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate
open Real (exp pi)
variable {x t : ℝ} {a f b c d τ : ℚ} {w : ℕ} {B : Band}

structure Param where
  tau : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  seed : Auxiliary.Seed
  deriving DecidableEq

namespace Param
def v (p : Param) (x : ℝ) := 4*quad p.b p.c p.d x

def vForm (p : Param) (r : ℤ) (z : Form) :=
  (Form.lit 4).mul (Form.add r (Form.add r (Form.rat p.b) ((Form.rat p.c).mul z))
    ((Form.rat p.d).mul (z.pow 2)))

theorem v_ok (p : Param) : Form.Realizes p.vForm p.v := by
  intro r z g h
  apply ((Form.Rep.lit r 4).mul (((Form.Rep.rat r p.b).add
    ((Form.Rep.rat r p.c).mul h)).add ((Form.Rep.rat r p.d).mul (h.pow 2)))).congr
  intro t _
  norm_num [v,quad]

def expForm (p : Param) (r : ℤ) (z : Form) := taylor.form r (p.vForm r z)

theorem exp_ok (p : Param) :
    Form.Realizes p.expForm (fun t => taylor.value (p.v t)) :=
  fun hz => taylor.realizes (p.v_ok hz)

@[fun_prop] theorem cont_v (p : Param) : Continuous p.v := by unfold v quad; fun_prop

end Param

def centerForm (a f : ℚ) (r : ℤ) (z : Form) :=
  let y := Form.add r (Form.lit 1) z
  Form.add r (y.pow 2) (((Form.sub r ((Form.rat f).mul y)
    (Form.rat (2*Band.rate))).mul (Form.rat a⁻¹)).pow 2)

theorem center_ok (a f : ℚ) : Form.Realizes (centerForm a f) (central a f) := by
  intro r z g h
  have hy := (Form.one_form r).add h
  apply ((hy.pow 2).add (((((Form.Rep.rat r f).mul hy).sub
    (Form.Rep.rat r (2*Band.rate))).mul (Form.Rep.rat r a⁻¹)).pow 2)).congr
  intro t _
  simp [central,Band.cast_rate,div_eq_mul_inv]

@[fun_prop] theorem cont_central (a f : ℚ) : Continuous (central a f) := by
  unfold central
  fun_prop

end
end Leech24.QuadraticFit
