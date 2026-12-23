import Leech24.StretchCap
import Leech24.ChargeRanges

/-!
# Choice of the certificate from the trace, covering bound and determinant
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {K : ℝ}

variable {l u c X Y p r₀ : ℝ}

variable {J L₀ : ℝ}

inductive Row9
  | low
  | high
  deriving DecidableEq

def Row9.level : Row9 → ℝ
  | .low => 10
  | .high => 18

def Row9.mean : Row9 → Charge
  | .low => charge10
  | .high => charge18

def Profitable (S : Strain T) (r : Row9) :=
  r.mean.value S.δ < target9 S.J r.level

theorem Strain.choice (S : Strain T) (ht : traceH T.toLinearMap < 0.735)
    (he : detSmall T) (hc : DeformedCover T) : ∃ r, Profitable S r := by
  have hl := S.c15 ht he hc
  have hb (i) := (S.caps_all (S.first_cut ht he) hc i).2.2.1
  rcases le_total S.J 94 with hu|hu
  · exact ⟨.low,range10 hl.le hu S.bounded S.sum_zero hb⟩
  rcases le_total S.J 119 with hj|hj
  · exact ⟨.high,range18 hu hj S.bounded S.sum_zero hb⟩
  exact ⟨.high,range_top hj S.bounded S.sum_zero⟩

end
end Leech24.Rigidity
