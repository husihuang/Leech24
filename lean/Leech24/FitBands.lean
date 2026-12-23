import Leech24.FitForms

/-!
# The two polynomial inequalities on a single closed band
-/
namespace Leech24.QuadraticFit
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate
open Real (exp pi)
variable {x t : ℝ} {a f b c d τ : ℚ} {w : ℕ} {B : Band}

namespace Param
variable {p : Param} {u : Tone} {cs : List ℚ}

def scale (p : Param) (a : ℚ) := (2*a*p.tau/Band.rate^2)^2

def leftForm (p : Param) (u : Tone) (B : Band) (r : ℤ) (z : Form) :=
  let y := B.distForm r z
  Form.sub r ((Form.sub r (centerForm u.a u.f r y) (Form.rat ε)).mul (p.expForm r y)) (Form.lit 1)

def rightForm (p : Param) (u : Tone) (B : Band) (r : ℤ) (z : Form) :=
  let y := B.distForm r z
  Form.sub r (p.expForm r y)
    ((Form.add r (centerForm u.a u.f r y) (Form.rat ε)).mul (Form.rat (p.scale u.a)))

def left (p : Param) (u : Tone) (x : ℝ) :=
  (central u.a u.f x - (ε:ℝ))*taylor.value (p.v x) - 1

def right (p : Param) (u : Tone) (x : ℝ) :=
  taylor.value (p.v x) - (central u.a u.f x + (ε:ℝ))*p.scale u.a

theorem left_ok (p : Param) (u : Tone) (B : Band) :
    Form.Realizes (p.leftForm u B) (fun t => p.left u (B.dist t)) :=
  fun {r _ _} h => ((((center_ok u.a u.f (B.dist_ok h)).sub (Form.Rep.rat r ε)).mul
    (p.exp_ok (B.dist_ok h))).sub (Form.one_form r))

theorem right_ok (p : Param) (u : Tone) (B : Band) :
    Form.Realizes (p.rightForm u B) (fun t => p.right u (B.dist t)) :=
  fun {r _ _} h => (p.exp_ok (B.dist_ok h)).sub
    (((center_ok u.a u.f (B.dist_ok h)).add (Form.Rep.rat r ε)).mul (Form.Rep.rat r _))

def tests (p : Param) (u : Tone) (w : ℕ) (B : Band) :=
  decide (B.a < B.b) && Form.unitTest (p.leftForm u B) w && Form.unitTest (p.rightForm u B) w

theorem band (hc : p.tests u w B = true) (hl : B.a ≤ x) (hu : x ≤ B.b) :
    0 ≤ p.left u x ∧ 0 ≤ p.right u x := by
  simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨t,ht,he⟩ := Band.covers hl hu hc.1.1 B.s
  change B.dist t = x at he
  subst x
  exact ⟨Form.on_unit (f := fun z => p.left u (B.dist z)) (t := t) (p.left_ok u B) (by unfold left; fun_prop) hc.1.2 ht,
    Form.on_unit (f := fun z => p.right u (B.dist z)) (t := t) (p.right_ok u B) (by unfold right; fun_prop) hc.2 ht⟩

end Param
end
end Leech24.QuadraticFit
