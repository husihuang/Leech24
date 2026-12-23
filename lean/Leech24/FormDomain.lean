import Leech24.FormSum

/-!
# Interval and ray tests from nonnegative coefficients
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
namespace Form
open Code
variable {r : ℤ} {a b : Form} {f g : ℝ → ℝ} {t : ℝ} {w : ℕ}
def line (r : ℤ) (l u : ℚ) :=
  add r (rat l) ((rat (u-l)).mul (arg r))

def last (r : ℤ) (l : ℚ) :=
  add r (rat l) (ray r)

theorem Rep.line (r : ℤ) (l u : ℚ) :
    Rep r (Form.line r l u) (fun t => (l:ℝ) + ((u:ℝ) - l) * param t) := by
  simpa only [Rat.cast_sub] using (rat r l).add ((rat r (u-l)).mul (arg r))

theorem Rep.last (r : ℤ) (l : ℚ) :
    Rep r (Form.last r l) (fun t => (l:ℝ) + t) :=
  (rat r l).add (ray r)

theorem surj {l u x : ℝ} (hl : l ≤ x) (hu : x < u) :
    ∃ t : ℝ, 0 ≤ t ∧ x = l+(u-l)*param t := by
  have hh := sub_pos.mpr hu
  refine ⟨(x-l)/(u-x),div_nonneg (sub_nonneg.mpr hl) hh.le,?_⟩
  have hm : 0 < u-l := by linarith
  rw [param,show 1+(x-l)/(u-x) = (u-l)/(u-x) by field_simp; ring]
  field_simp
  ring

theorem open_interval {l u : ℚ} (h :
    Rep (radix w) a (fun t => f ((l:ℝ)+((u:ℝ)-l)*param t)))
    (hc : Code.test w a.num = true) {x : ℝ} (hl : l ≤ x) (hu : x < u) : 0 ≤ f x := by
  obtain ⟨t,ht,rfl⟩ := surj hl hu
  exact h.nonneg hc ht

theorem closed_ray {l : ℚ} (h : Rep (radix w) a (fun t => f ((l:ℝ)+t)))
    (hc : Code.test w a.num = true) {x : ℝ} (hl : l ≤ x) : 0 ≤ f x := by
  simpa using h.nonneg hc (sub_nonneg.mpr hl)

end Form

end
end Leech24.Cert
