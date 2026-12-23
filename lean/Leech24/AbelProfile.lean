import Leech24.Profile
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Module

/-!
# Reordering tangent slopes and summing by parts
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

theorem abel_nonneg (f g : ℕ → ℝ)
    (ha : ∀ j, j < 23 → f (j+1) ≤ f j)
    (hz : ∑ j ∈ range 24, g j = 0)
    (hp : ∀ n, 1 ≤ n → n ≤ 23 → 0 ≤ ∑ j ∈ range n, g j) :
    0 ≤ ∑ j ∈ range 24, f j * g j := by
  have h := sum_range_by_parts f g 24
  simp only [smul_eq_mul,hz,mul_zero] at h
  rw [h]
  apply sub_nonneg.mpr
  refine sum_nonpos fun j hj => ?_
  have hj' : j < 23 := mem_range.mp hj
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha j hj'))
    (hp (j+1) (by omega) (by omega))

theorem caps.majorize (hp : caps d) (hd : ∑ i, d i = 0) (hu : ∀ i, d i ≤ K)
    (F : ℝ → ℝ) (slope : Ax → ℝ)
    (ht : ∀ i j, j < 24 → slope i * (edge K j - d i) ≤ F (edge K j) - F (d i)) :
    ∑ i, F (d i) ≤ ∑ j ∈ range 24, F (edge K j) := by
  let e := Tuple.sort (fun i => -slope i)
  let p := fun j => e (coord j)
  have hsum (G : Ax → ℝ) : ∑ j ∈ range 24, G (p j) = ∑ i, G i :=
    (to_range (fun i => G (e i))).symm.trans (Equiv.sum_comp e G)
  have ha : ∀ j, j < 23 → slope (p (j+1)) ≤ slope (p j) := by
    intro j hj
    have hh : coord j ≤ coord (j+1) := by
      change (coord j).val ≤ (coord (j+1)).val
      rw [coord_lt (by omega : j < 24),coord_lt (by omega : j+1 < 24)]
      omega
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -slope i) hh)
  have hz : ∑ j ∈ range 24, (edge K j - d (p j)) = 0 := by
    rw [sum_sub_distrib,total_edge,hsum d,hd,sub_self]
  have hm := abel_nonneg (fun j => slope (p j)) _ ha hz (by
    intro n hl hr
    rw [sum_sub_distrib,edge_sum]
    exact sub_nonneg.mpr (hp.prefix hu e hl hr))
  rw [← hsum (fun i => F (d i)),← sub_nonneg,← sum_sub_distrib]
  exact hm.trans (sum_le_sum fun j hj => ht _ j (mem_range.mp hj))

end
end Leech24.Rigidity
