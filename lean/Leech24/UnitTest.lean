import Leech24.DigitMask
import Leech24.IntervalChain

/-!
# Positivity on a closed unit interval
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
namespace Form
open Code
variable {r : ℤ} {a b : Form} {f g : ℝ → ℝ} {t : ℝ} {w : ℕ}

def unitTest (φ : ℤ → Form → Form) (w : ℕ) :=
  (φ (radix w) (arg (radix w))).num.fast w

theorem on_unit {φ : ℤ → Form → Form} (he : Realizes φ f) (hf : Continuous f)
    (hc : unitTest φ w = true) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ f t := by
  have hi : Set.Ico (0:ℝ) 1 ⊆ {x | 0 ≤ f x} := by
    intro x hx
    obtain ⟨u,hu,hh⟩ := surj hx.1 hx.2
    simp only [sub_zero,one_mul,zero_add] at hh
    rw [Set.mem_setOf,hh]
    exact (he (Rep.arg (radix w))).nonneg (Code.test_of_fast hc) hu
  have hh := closure_minimal hi (isClosed_le continuous_const hf)
  rw [closure_Ico zero_ne_one] at hh
  exact hh ht

def mapLine (l h : ℚ) (r : ℤ) (z : Form) :=
  add r (rat l) ((rat h).mul z)

theorem line_ok (l h : ℚ) :
    Realizes (mapLine l h) (fun x => (l:ℝ)+h*x) :=
  fun hz => (Rep.rat _ l).add ((Rep.rat _ h).mul hz)

theorem literals (r : ℤ) (n : ℕ) : Rep r (lit n) (fun _ => (n:ℝ)) := by
  simpa using Rep.lit r (n:ℤ)

theorem one_form (r : ℤ) : Rep r (lit 1) (fun _ => 1) := by
  simpa using Rep.lit r 1

theorem zero_form (r : ℤ) : Rep r (lit 0) (fun _ => 0) := by
  simpa using Rep.lit r 0

end Form

end
end Leech24.Cert
