import Leech24.SegmentForms

/-!
# Encoding the cubic correction numerator
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d t : ℝ} {s : Bool}

namespace Band
variable {B : Band} {p : Plan}

open Cert

def heightQ (s : Bool) : ℚ := if s then 1 else 0

theorem height_eq (s : Bool) : (heightQ s:ℝ) = height s := by
  cases s <;> simp [heightQ,height]

def affForm (B : Band) (u : Aff) (r : ℤ) (z : Form) :=
  Form.mapLine u.c u.m r (B.distForm r z)

def numForm (B : Band) (p : Plan) (r : ℤ) (z : Form) :=
  let U := B.affForm (B.Z p) r z
  let V := B.affForm (B.T p) r z
  let k := Form.rat (p.k * heightQ B.s)
  let D := Form.rat (1-24*heightQ B.s)
  let e := B.devForm r z
  Form.add r ((B.denForm r z).mul (Form.sub r (Form.add r k V) (U.mul D)))
    ((U.mul (Form.lit 23)).mul (e.pow 2))

theorem aff_ok (B : Band) (u : Aff) :
    Form.Realizes (B.affForm u) (fun t => u.val (B.dist t)) :=
  fun h => Form.line_ok u.c u.m (B.dist_ok h)

theorem num_ok (B : Band) (p : Plan) : Form.Realizes (B.numForm p) (B.num p) := by
  intro r a f h
  have hu := B.aff_ok (B.Z p) h
  have hv := B.aff_ok (B.T p) h
  have hk := Form.Rep.rat r (p.k*heightQ B.s)
  have hd := Form.Rep.rat r (1-24*heightQ B.s)
  apply (((B.den_ok h).mul ((hk.add hv).sub (hu.mul hd))).add
    ((hu.mul (Form.Rep.lit r 23)).mul ((B.dev_ok h).pow 2))).congr
  intro t _
  simp [num,height_eq]

@[fun_prop] theorem cont_num (B : Band) (p : Plan) : Continuous (B.num p) := by
  unfold num Window.dev Aff.val
  fun_prop

end Band

end
end Leech24.Radial
