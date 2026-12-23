import Leech24.GramSums
import Leech24.LogQuadratic

/-!
# Determinant estimates, including the small-trace regime
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {F : Space →ₗ[ℝ] Space} {b : OrthonormalBasis Ax ℝ Space} {r : Ax → ℝ}
open Real

theorem Diagonalizes.pos (h : Diagonalizes F b r) (hw : MetricWindow F)
    (i : Ax) : 0 < r i := lt_of_lt_of_le (by norm_num) (h.range hw i).1

theorem Diagonalizes.det_pos (h : Diagonalizes F b r) (hw : MetricWindow F) :
    0 < |LinearMap.det F| := by
  have he : 0 < (LinearMap.det F)^2 := h.det.symm ▸ Finset.prod_pos fun i _ => h.pos hw i
  exact abs_pos.mpr (fun hh => by rw [hh] at he; norm_num at he)

theorem Diagonalizes.log_sum (h : Diagonalizes F b r) (hw : MetricWindow F) :
    2 * log |LinearMap.det F| = ∑ i, log (r i) := by
  rw [← Real.log_prod _ _ (fun i _ => (h.pos hw i).ne'),← h.det,log_pow,Nat.cast_ofNat,log_abs]

theorem log_support (h : MetricWindow F) :
    traceH F - 4/5*frobSq F ≤ 2 * log |LinearMap.det F| := by
  obtain ⟨b,r,hb⟩ := gram_decomp F
  rw [hb.log_sum h,← hb.trace,← hb.frob,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => log_lower (hb.range h i).1

theorem det_upper (h : MetricWindow F) {u : ℝ} (hu : 0 ≤ u) (hT : traceH F ≤ u) :
    |LinearMap.det F| ≤ (1+u/24)^12 := by
  obtain ⟨b,r,hb⟩ := gram_decomp F
  let v := 1+u/24
  have hv : 0 < v := by unfold v; positivity
  have hi (i : Ax) : log (r i) - log v ≤ r i / v - 1 := by
    rw [← Real.log_div (hb.pos h i).ne' hv.ne']
    exact log_le_sub_one_of_pos (div_pos (hb.pos h i) hv)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,
    Finset.sum_const,Finset.card_univ,show Fintype.card Ax = 24 by simp [Ax],
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,← hb.log_sum h] at hh
  have hl := hb.trace
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card Ax = 24 by simp [Ax],nsmul_eq_mul,Nat.cast_ofNat] at hl
  have he : (∑ i, r i)/v ≤ 24 := (div_le_iff₀ hv).mpr (by unfold v; linarith only [hl,hT])
  change |LinearMap.det F| ≤ v^12
  rw [← Real.log_le_log_iff (hb.det_pos h) (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [hh,he]

variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem Prepared.det_lower (a : Prepared f t s) :
    885/1000 < |LinearMap.det (synth f)| := by
  obtain ⟨b,r,hb⟩ := gram_decomp (synth f)
  have ht := log_le_sub_one_of_pos (hb.det_pos a.window)
  have hh := log_support a.window
  rw [a.traceH] at hh
  rcases le_total (tr t) (22/100) with h|h
  · linarith only [hh,ht,h,a.frob.trans (a.small_cost h)]
  have he := (a.cap_80 (by linarith only [a.small])).2
  linarith only [hh,ht,h,he]

end
end Leech24.Extraction
