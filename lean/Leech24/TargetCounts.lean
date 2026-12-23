import Leech24.OuterCounts

/-!
# Counting the targets and pairs of points tested in Appendix F.8
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

def earlier (c : Fin 8 → ℕ) (k : Fin 8) := ∑ i, if i < k then c i else 0

def targets (a b c : Fin 8 → ℕ) := a 2 + b 2 + ∑ i, if 2 ≤ i then c i else 0

def comparisons (a b c : Fin 8 → ℕ) :=
  a 2 * earlier a 2 + b 2 * earlier b 2 +
    ∑ i, if 2 ≤ i then c i * earlier c i else 0

theorem totals (h : Table) :
    targets (rowOf hole7) (rowOf hole9) (rowOf hole25) = 422 ∧
    comparisons (rowOf hole7) (rowOf hole9) (rowOf hole25) = 31716 ∧
    rowOf hole7 2 + rowOf hole9 2 + rowOf hole25 2 = 282 ∧ earlier (rowOf hole25) 7 = 120 := by
  rw [h.1,h.2.1,h.2.2]
  decide +kernel

theorem target_counts (h : Table) :
    {x | Level hole7.hole x 2}.ncard = 196 ∧
    {x | Level hole9.hole x 2}.ncard = 81 ∧
    {x | Level hole25.hole x 2}.ncard = 5 ∧
    {x | Level hole25.hole x 7}.ncard = 55 := by
  exact ⟨(row_outer hole7 2 (by decide)).trans ((congrFun h.1 2).trans rfl),
    (row_outer hole9 2 (by decide)).trans ((congrFun h.2.1 2).trans rfl),
    (row_outer hole25 2 (by decide)).trans ((congrFun h.2.2 2).trans rfl),
    (row_outer hole25 7 (by decide)).trans ((congrFun h.2.2 7).trans rfl)⟩

end
end Leech24.Counting
