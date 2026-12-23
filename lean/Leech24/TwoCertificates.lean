import Leech24.CycleCriterion
import Leech24.CycleCert9_10
import Leech24.CycleCert9_18
import Leech24.HoleData9

/-!
# Both certified obstructions for any isometric configuration of three nine-cycles
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {a b : Fin r} {y : Fin r → Fin n → Space}

open Rigidity
variable {T : Space ≃L[ℝ] Space} {S : Strain T} {A : Hole Standard.Λ (Fin r) (Fin n)}

variable {F : Form} {X : Atlas n}

def selected : Row9 → Form
  | .low => Cert9_10.form
  | .high => Cert9_18.form

theorem selected_checked (r : Row9) : Checked atlas9 (selected r) := by
  cases r
  · exact Cert9_10.checked
  exact Cert9_18.checked

theorem selected_level (r : Row9) : (selected r).level = r.level := by
  cases r
  · exact Cert9_10.level
  exact Cert9_18.level

theorem cycle_barrier {A : Hole Standard.Λ (Fin 3) (Fin 9)} (hg : IsGram A.y)
    (hc : DeformedCover T) (S : Strain T) (r : Row9) :
    target9 S.J r.level ≤ totalCharge (selected r) S A := by
  have hh := (selected_checked r).barrier hg hc S
  rw [selected_level] at hh
  apply le_trans _ hh
  unfold target9
  push_cast
  exact le_of_eq (congrArg (min r.level) (by ring))

theorem cycle_obstruction {A : Hole Standard.Λ (Fin 3) (Fin 9)} (hg : IsGram A.y)
    (hc : DeformedCover T) (S : Strain T) (r : Row9) (hp : Profitable S r) :
    r.mean.value S.δ < totalCharge (selected r) S A :=
  lt_of_lt_of_le hp (cycle_barrier hg hc S r)

theorem reference_obstruction (hc : DeformedCover T) (S : Strain T)
    (r : Row9) (hp : Profitable S r) :
    r.mean.value S.δ < totalCharge (selected r) S hole9.hole :=
  cycle_obstruction hole9.metric hc S r hp

end
end Leech24.Cycles
