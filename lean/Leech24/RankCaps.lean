import Leech24.AllTrials
import Leech24.Strain

/-!
# Sharp partial-sum tests and the two extreme eigenvalue bounds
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

def caps (d : Ax → ℝ) :=
  ∀ s : Finset Ax, s.Nonempty → s.card ≤ 23 → ∑ i ∈ s, d i < cutoff s.card

theorem caps_of (h : admitted b d) (hd : ∑ i, d i = 0) : caps d := by
  intro s hs hu
  obtain ⟨a,l,c,ht⟩ := trials s.card (Finset.card_pos.mpr hs) hu
  exact bound_trial h hd hs ht

theorem caps.single (h : caps d) (i : Ax) : d i < 34.4 := by
  simpa [cutoff] using h {i} (Finset.singleton_nonempty _) (by simp)

theorem caps.other (h : caps d) (hd : ∑ i, d i = 0) (i : Ax) : -3.3 < d i := by
  let s := Finset.univ.erase i
  have hc : s.card = 23 := by simp [s,Ax]
  have hs := h s (Finset.card_pos.mp (by omega)) hc.le
  rw [hc,show cutoff 23 = 3.3 by norm_num [cutoff,min_def]] at hs
  have hh := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
  rw [hd] at hh
  change d i + ∑ j ∈ s, d j = 0 at hh
  linarith

namespace Strain
variable (S : Strain T)

theorem evaluated (S : Strain T) (x : Space) :
    q (T x) = q x + S.μ*(q x + quad S.basis S.δ x) := by
  rw [show T x = T.toLinearMap x from rfl,at_diag S.diag,← quad_one S.basis x]
  unfold quad eigen
  rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem nonnegative : admitted S.basis S.δ := by
  intro z hz
  have hh := S.pack.shell hz
  rw [S.evaluated,unit_q hz] at hh
  exact nonneg_of_mul_nonneg_right (by linarith only [hh]) S.pos

theorem bounded : caps S.δ := caps_of S.nonnegative S.sum_zero
theorem above (i : Ax) : -3.3 < S.δ i := S.bounded.other S.sum_zero i
theorem below (i : Ax) : S.δ i < 34.4 := S.bounded.single i

theorem uniform_lower (S : Strain T) (x : Space) : (1-2.3*S.μ)*q x ≤ q (T x) := by
  have hh : -3.3*q x ≤ quad S.basis S.δ x := by
    rw [← quad_one S.basis x]
    unfold quad
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (S.above i).le (sq_nonneg _)
  rw [S.evaluated]
  linarith only [mul_le_mul_of_nonneg_left hh S.pos.le]

end Strain

end
end Leech24.Rigidity
