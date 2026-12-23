import Leech24.ClearedCost
import Leech24.UnitTest

/-!
# Rational encoding of the radial coordinate change
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d t : ℝ} {s : Bool}

namespace Band
variable {B : Band} {p : Plan}

open Cert

def lengthForm (B : Band) := Form.mapLine B.l (B.r-B.l)
def distForm (B : Band) := Form.mapLine B.a (B.b-B.a)
def devForm (B : Band) (r : ℤ) (z : Form) :=
  (Form.sub r (B.lengthForm r z) (Form.lit 8)).mul (Form.rat (1/8))

def denForm (B : Band) (r : ℤ) (z : Form) :=
  if 2 ≤ B.a then Form.lit 1 else Form.add r (Form.lit 1) ((Form.lit 2).mul (B.devForm r z))

theorem length_ok (B : Band) : Form.Realizes B.lengthForm B.x := by
  intro r a f h
  apply (Form.line_ok B.l (B.r-B.l) h).congr
  intro t _
  rw [x_line,Rat.cast_sub]

theorem dist_ok (B : Band) : Form.Realizes B.distForm B.dist := by
  intro r a f h
  apply (Form.line_ok B.a (B.b-B.a) h).congr
  intro t _
  rw [dist,Rat.cast_sub]

theorem dev_ok (B : Band) :
    Form.Realizes B.devForm (fun t => Window.dev (B.x t)) := by
  intro r a f h
  apply (((B.length_ok h).sub (Form.Rep.lit r 8)).mul (Form.Rep.rat r (1/8))).congr
  intro t _
  norm_num [Window.dev]
  ring

theorem den_ok (B : Band) : Form.Realizes B.denForm B.den := by
  intro r a f h
  by_cases ha : 2 ≤ B.a
  · simpa only [denForm,den,if_pos ha] using Form.one_form r
  simp only [denForm,den,if_neg ha]
  apply ((Form.one_form r).add ((Form.Rep.lit r 2).mul (B.dev_ok h))).congr
  intro t _
  norm_num

@[fun_prop] theorem cont_dist (B : Band) : Continuous B.dist := by unfold dist; fun_prop

@[fun_prop] theorem cont_x (B : Band) : Continuous B.x := by
  simp_rw [show B.x = (fun t => (B.l:ℝ)+((B.r:ℝ)-B.l)*t) from funext B.x_line]
  fun_prop

@[fun_prop] theorem cont_den (B : Band) : Continuous B.den := by
  unfold den Window.dev
  by_cases ha : 2 ≤ B.a <;> simp only [ha,if_true,if_false] <;> fun_prop

end Band

end
end Leech24.Radial
