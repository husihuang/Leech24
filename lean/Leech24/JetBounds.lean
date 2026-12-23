import Leech24.ExponentialJet
import Leech24.HomogeneousEval

/-!
# Rational polynomial majorants and minorants on the closed unit interval
-/
namespace Leech24.Enclose
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Complex (I)
open Cert
variable {x y n d e : ℤ} {z u v : ℂ} {t : ℝ}

variable {p : Z} {a b : Ball} {k m : ℕ}

namespace Jet

variable {j : Jet} {f : ℝ → ℝ} {up : Bool}

def signed (up : Bool) (e : ℤ) := if up then e else -e
def value (j : Jet) (up : Bool) (t : ℝ) :=
  (Code.series t j.re + (signed up j.err:ℝ)) / scale

def form (j : Jet) (up : Bool) (r : ℤ) (x : Form) :=
  (Form.add r (Form.eval r x j.re) (Form.lit (signed up j.err))).mul (Form.rat (scale:ℚ)⁻¹)

theorem realizes (j : Jet) (up : Bool) : Form.Realizes (j.form up) (j.value up) := by
  intro r a g ha
  apply (((ha.eval j.re).add (Form.Rep.lit _ _)).mul (Form.Rep.rat r (scale:ℚ)⁻¹)).congr
  intro t _
  simp [value,div_eq_mul_inv]

theorem series_continuous (l : List ℤ) : Continuous (fun t => Code.series t l) := by
  induction l with
  | nil => exact continuous_const
  | cons z l ih => exact continuous_const.add (continuous_id.mul ih)

theorem continuous (j : Jet) (up : Bool) : Continuous (j.value up) :=
  ((series_continuous j.re).add continuous_const).div_const _

theorem encloses {x : ℝ} (h : |(scale:ℝ)*x-Code.series t j.re| ≤ (j.err:ℝ)) :
    j.value false t ≤ x ∧ x ≤ j.value true t := by
  rw [abs_le] at h
  simp only [value,signed,Bool.false_eq_true,if_false,if_true,Int.cast_neg]
  rw [div_le_iff₀ real_scale,le_div_iff₀ real_scale]
  constructor <;> linarith only [h.1,h.2]

theorem segment {q s : Input} (hc : q.valid s = true) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (q.jet s).value false t ≤ q.exactRe s t ∧ q.exactRe s t ≤ (q.jet s).value true t :=
  encloses (q.jet_ok hc ht)

end Jet

end
end Leech24.Enclose
