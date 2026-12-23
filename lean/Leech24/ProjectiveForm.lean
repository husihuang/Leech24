import Leech24.PositiveRadix

/-!
# Rational polynomials on rays and closed intervals
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
/-- Represents a rational polynomial in a parameter with denominator
`den * (1+t)^deg`. The numerator is evaluated at the indicated radix. -/
structure Form where
  num : Code
  den : ℕ
  deg : ℕ

def param (t : ℝ) := t/(1+t)

namespace Form
open Code
variable {r : ℤ} {a b : Form} {f g : ℝ → ℝ} {t : ℝ} {w : ℕ}

def lit (z : ℤ) : Form := ⟨Code.lit z,1,0⟩
def rat (q : ℚ) : Form := ⟨Code.lit q.num,q.den,0⟩
def ray (r : ℤ) : Form := ⟨var r,1,0⟩
def arg (r : ℤ) : Form := ⟨var r,1,1⟩

def norm (a : Form) (t : ℝ) : ℝ := a.den * (1+t)^a.deg

structure Rep (r : ℤ) (a : Form) (f : ℝ → ℝ) : Prop where
  pos : 0 < a.den
  represents : ∃ g, Models r a.num g ∧ ∀ t, 0 ≤ t → g t = a.norm t * f t

namespace Rep

theorem norm_pos (h : Rep r a f) (ht : 0 ≤ t) : 0 < a.norm t := by
  have := h.pos
  unfold norm; positivity

theorem lit (r z : ℤ) : Rep r (Form.lit z) (fun _ => (z:ℝ)) :=
  ⟨Nat.one_pos,_,Models.lit _ _,fun _ _ => by simp [norm,Form.lit]⟩

theorem rat (r : ℤ) (q : ℚ) : Rep r (Form.rat q) (fun _ => (q:ℝ)) := by
  refine ⟨q.den_pos,_,Models.lit _ _,fun t _ => ?_⟩
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  simp [norm,Form.rat,Rat.cast_def]
  field_simp

theorem ray (r : ℤ) : Rep r (Form.ray r) (fun t => t) :=
  ⟨Nat.one_pos,_,Models.var _,fun _ _ => by simp [norm,Form.ray]⟩

theorem arg (r : ℤ) : Rep r (Form.arg r) param := by
  refine ⟨Nat.one_pos,_,Models.var _,fun t ht => ?_⟩
  simp [param,norm,Form.arg]
  field_simp

theorem congr (h : Rep r a f) (he : ∀ t, 0 ≤ t → f t = g t) : Rep r a g := by
  obtain ⟨u,hu,hh⟩ := h.represents
  exact ⟨h.pos,u,hu,fun t ht => by rw [hh t ht,he t ht]⟩

theorem nonneg (h : Rep (radix w) a f) (hc : Code.test w a.num = true)
    (ht : 0 ≤ t) : 0 ≤ f t := by
  obtain ⟨u,hu,he⟩ := h.represents
  have hp := hu.nonneg hc ht
  rw [he t ht] at hp
  exact nonneg_of_mul_nonneg_right hp (h.norm_pos ht)

end Rep
end Form

end
end Leech24.Cert
