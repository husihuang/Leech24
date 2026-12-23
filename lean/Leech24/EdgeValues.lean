import Leech24.Profile

/-!
# The six values of the extremal comparison vector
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

set_option maxHeartbeats 1400000 in
theorem edge_total (K : ℝ) (F : ℝ → ℝ) :
    ∑ j ∈ range 24, F (edge K j) =
       F K + F (34.6-K) + 4*F 0 + F (-0.1) + 12*F (-1.5) + 5*F (-3.3) := by
  norm_num [sum_range_succ,edge,profile,cutoff,min_def]
  ring

set_option maxHeartbeats 1400000 in
theorem edge_cases (K : ℝ) (h : n < 24) :
    edge K n = K ∨ edge K n = 34.6-K ∨ edge K n = 0 ∨
      edge K n = -0.1 ∨ edge K n = -1.5 ∨ edge K n = -3.3 := by
  interval_cases n <;> norm_num [edge,profile,cutoff,min_def]

theorem edge_lower (hl : 23 ≤ K) (hu : K ≤ 34.4) (hn : n < 24) : -3.3 ≤ edge K n := by
  rcases edge_cases K hn with h|h|h|h|h|h <;> rw [h] <;> linarith

end
end Leech24.Rigidity
