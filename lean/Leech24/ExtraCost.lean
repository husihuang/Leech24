import Leech24.BandJet

/-!
# A polynomial upper bound for the radial correction after rescaling
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d t : ℝ} {s : Bool}

namespace Band
variable {B : Band} {p : Plan}

open Cert Enclose Intermediate

def outer (B : Band) : Bool := !B.s && decide (2 ≤ B.a)

def surcharge (B : Band) (p : Plan) (t : ℝ) :=
  if B.outer then 0 else B.num p t * B.growth.value false t + width B.growth

def extra (B : Band) (p : Plan) (r : ℤ) (z : Form) :=
  if B.outer then Form.lit 0 else
    Form.add r ((B.numForm p r z).mul (B.growth.form false r z)) (Form.rat (width B.growth))

theorem extra_ok (B : Band) (p : Plan) : Form.Realizes (B.extra p) (B.surcharge p) := by
  intro r a f h
  by_cases ho : B.outer = true
  · simpa only [extra,surcharge,if_pos ho] using Form.zero_form r
  simp only [extra,surcharge,if_neg ho]
  exact ((B.num_ok p h).mul (B.growth.realizes false h)).add (Form.Rep.rat r _)

theorem extra_cont (B : Band) (p : Plan) : Continuous (B.surcharge p) := by
  unfold surcharge
  split
  · exact continuous_const
  exact (B.cont_num p |>.mul (B.growth.continuous false)).add continuous_const

def bounds (B : Band) (p : Plan) :=
  B.guard p && (B.outer || (B.waveValid (Wave.real rate) &&
    Form.unitTest (fun r z => Form.sub r (Form.lit 1) (B.numForm p r z)) 640))

theorem upper_cost (hp : p.Valid) (hc : B.bounds p = true)
    (hn : 0 ≤ B.dist t) (hb : InBand p.gap B.a B.b (B.dist t)) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < B.den t ∧ B.den t * p.side B.s (B.dist t) * Real.exp (p₀*B.x t) ≤ B.surcharge p t := by
  simp only [bounds,Bool.and_eq_true,Bool.or_eq_true] at hc
  obtain ⟨hd,he⟩ := correction hp hc.1 hn hb
  refine ⟨hd,?_⟩
  rw [surcharge]
  split
  next ho =>
    rw [outer,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ho
    have hle : 2 ≤ B.dist t := (show (2:ℝ) ≤ B.a by exact_mod_cast ho.2).trans hb.lo
    have hx : 10 ≤ axis B.s (B.dist t) := by rw [ho.1]; simp [axis]; linarith
    rw [← p.side_eq (by linarith) (by linarith),Plan.at_ten hp hx]
    simp
  next ho =>
    obtain ⟨hv,hu⟩ := hc.2.resolve_left ho
    have hr : Form.Realizes (fun r z => Form.sub r (Form.lit 1) (B.numForm p r z))
        (fun t => 1-B.num p t) := fun h => (Form.one_form _).sub (B.num_ok p h)
    have hle := Form.on_unit hr (continuous_const.sub (B.cont_num p)) hu ht
    rw [← he]
    exact growth_upper hv ht (sub_nonneg.mp hle)

end Band

end
end Leech24.Radial
