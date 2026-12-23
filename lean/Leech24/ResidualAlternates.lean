import Leech24.TwoEntries
import Leech24.MixedAxis
import Leech24.ZeroDiagonal

/-!
# An order-eight residual is alternating on every octad
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

variable {R S : Mult I} {g : Rot}

open Function
variable [DecidableEq I] {s : Finset I}

theorem Reduced.alternating (hr : Reduced R) (hc : Oct c) (hab : a ≠ b) :
    entry R c + entry R (c ∘ Equiv.swap a b) = 0 := by
  obtain ⟨g,hg,hi,hj⟩ := mixed_axis (hc.1.ne hab)
  let x := g (basisVec 0)
  have eq := hr.two_terms hc hab x
  have hz := hr.on_orbit hc.order hab _ hg 0 (patch_a hab x x)
    (patch_b (x := fun i => basisVec (c i)) a b x x)
  rw [hz] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero hi hj)

theorem Reduced.rigid (hr : Reduced R) (hn : Fintype.card I ≤ 8)
    (hab : a ≠ b)
    (hs : ∀ c, Oct c → entry R (c ∘ Equiv.swap a b) = entry R c) :
    R = 0 := by
  apply entries_zero
  intro c
  by_contra he
  have hc := hr.oct hn he
  have eq := hr.alternating hc hab
  rw [hs c hc] at eq
  exact he (by linarith only [eq])

end
end Leech24.Symmetry
