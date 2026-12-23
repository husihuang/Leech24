import Leech24.AbelProfile
import Leech24.EdgeValues

/-!
# A supporting line for the comparison of log determinants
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

def stepVal (μ t : ℝ) := 1 + μ*(1+t)

theorem step_pos {t : ℝ} (hl : 0 ≤ μ) (hu : μ ≤ 1/32) (h : -3.3 ≤ t) :
    0 < stepVal μ t := by
  unfold stepVal
  linarith [mul_le_mul_of_nonneg_left h hl]

theorem edge_pos (kl : 23 ≤ K) (ku : K ≤ 34.4) (hl : 0 ≤ μ) (hu : μ ≤ 1/32) (hn : n < 24) :
    0 < stepVal μ (edge K n) :=
  step_pos hl hu (edge_lower kl ku hn)

theorem tangent_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a ≤ (b-a)/a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  exact h.trans_eq (by rw [sub_div,div_self ha.ne'])

def logEdge (K μ : ℝ) := ∑ j ∈ range 24, Real.log (stepVal μ (edge K j))

theorem Strain.det_pos (S : Strain T) (hu : S.μ ≤ 1/32) (i : Ax) :
    0 < eigen S.μ S.δ i := step_pos S.pos.le hu (S.above i).le

theorem Strain.compare_det (S : Strain T) (hu : S.μ ≤ 1/32) 
    (kl : 23 ≤ K) (ku : K ≤ 34.4) (hb : ∀ i, S.δ i ≤ K) :
    logEdge K S.μ ≤ Real.log (LinearMap.det T.toLinearMap ^ 2) := by
  rw [S.diag.det,Real.log_prod _ _ (fun i _ => (S.det_pos hu i).ne')]
  have hh := S.bounded.majorize S.sum_zero hb
    (fun t => -Real.log (stepVal S.μ t)) (fun i => -S.μ/stepVal S.μ (S.δ i)) (by
      intro i j hj
      have ht := tangent_log (step_pos S.pos.le hu (S.above i).le) (edge_pos kl ku S.pos.le hu hj)
      have he : -S.μ / stepVal S.μ (S.δ i) * (edge K j - S.δ i) =
          -((stepVal S.μ (edge K j) - stepVal S.μ (S.δ i)) / stepVal S.μ (S.δ i)) := by
        unfold stepVal; ring
      rw [he]
      linarith only [ht])
  rw [sum_neg_distrib,sum_neg_distrib,neg_le_neg_iff] at hh
  exact hh

end
end Leech24.Rigidity
