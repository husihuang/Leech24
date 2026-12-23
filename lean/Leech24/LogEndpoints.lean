import Leech24.LogProfile

/-!
# Two exact products and the determinant bound throughout the interval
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

def edgeProduct (K μ : ℝ) :=
  stepVal μ K * stepVal μ (34.6-K) * stepVal μ 0 ^ 4 *
    stepVal μ (-0.1) * stepVal μ (-1.5) ^ 12 * stepVal μ (-3.3) ^ 5

theorem logEdge_eq (kl : 23 ≤ K) (ku : K ≤ 34.4) (hl : 0 ≤ μ) (hu : μ ≤ 1/32) :
    logEdge K μ = Real.log (edgeProduct K μ) := by
  have ha := step_pos hl hu (by linarith : (-3.3:ℝ) ≤ K)
  have hb := step_pos hl hu (by linarith : (-3.3:ℝ) ≤ 34.6-K)
  have hc := step_pos hl hu (by norm_num : (-3.3:ℝ) ≤ 0)
  have hd := step_pos hl hu (by norm_num : (-3.3:ℝ) ≤ -0.1)
  have he := step_pos hl hu (by norm_num : (-3.3:ℝ) ≤ -1.5)
  have hf := step_pos hl hu (le_refl (-3.3:ℝ))
  rw [logEdge,edge_total K (fun t => Real.log (stepVal μ t)),edgeProduct]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  rfl

def edgeSlope (K μ : ℝ) := ∑ j ∈ range 24, (1 + edge K j) / stepVal μ (edge K j)

theorem logEdge_tangent (kl : 23 ≤ K) (ku : K ≤ 34.4) {ν : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1/32)
    (h2 : 0 ≤ ν) (h3 : ν ≤ 1/32) :
    logEdge K ν - logEdge K μ ≤ (ν-μ)*edgeSlope K μ := by
  rw [logEdge,logEdge,← sum_sub_distrib,edgeSlope,Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  apply (tangent_log (edge_pos kl ku h0 h1 hj') (edge_pos kl ku h2 h3 hj')).trans_eq
  unfold stepVal; ring

theorem log_left56 : Real.log (400/289) < logEdge 23 (1/56) := by
  rw [logEdge_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  apply Real.log_lt_log (by norm_num)
  exact lt_trans (by norm_num : (400:ℝ)/289 < 1.389) (by norm_num [edgeProduct,stepVal])

theorem log_right56 : Real.log (400/289) < logEdge 23 (1/32) := by
  rw [logEdge_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  apply Real.log_lt_log (by norm_num)
  exact lt_trans (by norm_num : (400:ℝ)/289 < 1.616) (by norm_num [edgeProduct,stepVal])

theorem log_left40 : Real.log (400/289) < logEdge 34.4 (1/40) := by
  rw [logEdge_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  apply Real.log_lt_log (by norm_num)
  exact lt_trans (by norm_num : (400:ℝ)/289 < 1.401) (by norm_num [edgeProduct,stepVal])

theorem log_right40 : Real.log (400/289) < logEdge 34.4 (1/32) := by
  rw [logEdge_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  apply Real.log_lt_log (by norm_num)
  exact lt_trans (by norm_num : (400:ℝ)/289 < 1.448) (by norm_num [edgeProduct,stepVal])

theorem logEdge_gt (kl : 23 ≤ K) (ku : K ≤ 34.4) {m : ℝ} (hm : 0 ≤ m) (hl : m ≤ μ)
    (log_left : Real.log (400/289) < logEdge K m)
    (log_right : Real.log (400/289) < logEdge K (1/32)) (hu : μ ≤ 1/32) :
    Real.log (400/289) < logEdge K μ := by
  have h0 : 0 ≤ μ := by linarith
  rcases le_total 0 (edgeSlope K μ) with hh|hh
  · have he := logEdge_tangent kl ku h0 hu hm (hl.trans hu)
    linarith only [log_left,he,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hh]
  · have he := logEdge_tangent kl ku h0 hu (by norm_num : (0:ℝ) ≤ 1/32) le_rfl
    linarith only [log_right,he,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hh]

end
end Leech24.Rigidity
