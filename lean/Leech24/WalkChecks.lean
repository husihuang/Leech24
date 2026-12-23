import Leech24.Sampling

/-!
# All six closed-walk computations for cycles of lengths seven and nine
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {y₀ : I → Space} {a : I → ℝ} {E : I → I → ℝ} {p h : I}

open Cycles
variable [NeZero n] {f : Fin n → ℝ} {e : Fin n}

def Checks (n : ℕ) [NeZero n] (T : Sample → Triplet) :=
  ∀ s : Sample, Traces (s.num n) Cycles.edge = T s

theorem Checks.eq {T : Sample → Triplet} (h : Checks n T) (s : Sample) :
    raw (weight n s) (castMat Cycles.edge) = (T s).toData (s.den n) :=
  checked_traces (h s) _

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

def data7 : Sample → Triplet
  | .all => ⟨42,140,490⟩
  | .one => ⟨4,8,16⟩
  | .near => ⟨5408,333944,21934848⟩

theorem check7 : Checks 7 data7 := by
  intro s
  cases s <;> decide +kernel

def data9 : Sample → Triplet
  | .all => ⟨54,180,630⟩
  | .one => ⟨4,8,16⟩
  | .near => ⟨4032,194048,10134528⟩

theorem check9 : Checks 9 data9 := by
  intro s
  cases s <;> decide +kernel

end
end Leech24.Symmetry
