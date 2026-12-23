import Leech24.ShellTests

/-!
# Indicator functions for the three sections in Table C3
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
variable {m j₀ : ℕ} {u : Space}

def selectDot (d : ℝ) (w z : Space) : ℝ :=
  if ⟪z,w⟫ = d ∨ ⟪z,w⟫ = -d then 1 else 0

def transverse (w v z : Space) : ℝ := -⟪z,w⟫ * ⟪z,v⟫

theorem select_nonneg (d : ℝ) (w z : Space) : 0 ≤ selectDot d w z := by
  unfold selectDot; split <;> norm_num

theorem select_hit {a : ℝ} (h : 0 < selectDot a w x) :
    ⟪x,w⟫ = a ∨ ⟪x,w⟫ = -a := by
  unfold selectDot at h
  split at h <;> simp_all

theorem short_range {r : ℤ} (hz : x ∈ shell4) (hw : w ∈ Standard.Λ)
    (hq : q w = 2*(r:ℝ)) (hg : 4 < q w) :
    ∃ k : ℤ, ⟪x,w⟫ = k ∧ -r ≤ k ∧ k ≤ r := by
  have hx := (mem_sphere.mp hz).2
  apply shell_interval hz hw hq
  · intro he; rw [he,hx] at hg; linarith
  · intro he; rw [he,q_neg,hx] at hg; linarith

theorem case_four (hz : x ∈ shell4) (hw : w ∈ Standard.Λ)
    (hq : q w = 4) (ho : ⟪v,w⟫ = 0) :
    (∃ k : ℤ, ⟪x,w⟫ = k ∧ -2 ≤ k ∧ k ≤ 2) ∨
    (⟪x,w⟫ = 4 ∨ ⟪x,w⟫ = -4) ∧ ⟪x,v⟫ = 0 := by
  by_cases he : w = x
  · right
    subst w
    exact ⟨Or.inl ((real_inner_self_eq_norm_sq x).trans hq),(real_inner_comm _ _).trans ho⟩
  by_cases hn : w = -x
  · right
    subst w
    rw [inner_neg_right] at ho
    rw [inner_neg_right,real_inner_self_eq_norm_sq,← q,(mem_sphere.mp hz).2,real_inner_comm v x]
    simp [neg_eq_zero.mp ho]
  exact Or.inl (shell_interval (r := 2) hz hw (by norm_num [hq]) he hn)

end
end Leech24.Rigidity
