import Leech24.ShellTests

/-!
# Moment criteria for hitting a half-space on a selected section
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

variable {t : ℝ}

theorem hit_fourth (hn : ∀ z ∈ shell4, 0 ≤ f z)
    (h : t^2 * mean4 (fun z => f z * g z ^ 4) < mean4 (fun z => f z * g z ^ 6)) :
    ∃ z ∈ shell4, 0 < f z ∧ t < |g z| := by
  by_contra! hh
  apply h.not_ge
  rw [← mean4_mul]
  refine mean4_le fun z hz => ?_
  rcases (hn z hz).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul,mul_zero]
  have hl := sq_le_sq.mpr ((hh z hz he).trans (le_abs_self _))
  have hs := mul_le_mul_of_nonneg_right hl
    (mul_nonneg he.le (by positivity : 0 ≤ g z ^ 4))
  linarith only [hs]

theorem hit_fifth (hn : ∀ z ∈ shell4, 0 ≤ f z) (ht : 0 < t)
    (h3 : mean4 (fun z => f z * g z ^ 3) = 0)
    (h5 : mean4 (fun z => f z * g z ^ 5) = 0)
    (h : t^2 * mean4 (fun z => f z * g z ^ 2) < mean4 (fun z => f z * g z ^ 4)) :
    ∃ z ∈ shell4, 0 < f z ∧ t < g z := by
  let p := fun z => f z * (g z-t) * g z^2 * (g z+t)^2
  have he : mean4 p = mean4 (fun z => f z * g z ^ 5) +
      t*mean4 (fun z => f z * g z ^ 4) +
      (-t^2)*mean4 (fun z => f z * g z ^ 3) +
      (-t^3)*mean4 (fun z => f z * g z ^ 2) := by
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add,← mean4_add]
    exact mean4_congr fun z _ => by unfold p; ring
  have hh : 0 < mean4 p := by
    rw [he,h3,h5]
    linarith only [mul_lt_mul_of_pos_left h ht]
  obtain ⟨z,hz,hp⟩ := mean4_hit hh
  have hpos : 0 < f z * (g z-t) :=
    pos_of_mul_pos_left (pos_of_mul_pos_left hp (sq_nonneg _)) (sq_nonneg _)
  have hg := pos_of_mul_pos_right hpos (hn z hz)
  exact ⟨z,hz,pos_of_mul_pos_left hpos hg.le,sub_pos.mp hg⟩

end
end Leech24.Rigidity
