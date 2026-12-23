import Leech24.HighBounds

/-!
# Metric and determinant estimates in the high-class case
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem Balanced.spectral (a : Balanced f t) (x : Space) :
    0.49*q x ≤ q (synth f x) := by
  have he := (inner_sq_le (err (synth f)) (momentVec x)).trans
    (mul_le_mul_of_nonneg_right a.frob (q_nonneg _))
  have hq : q (momentVec x) = (q x)^2 := by
    rw [q,← real_inner_self_eq_norm_sq,tensor_sq,real_inner_self_eq_norm_sq]; rfl
  rw [moment_error,Frame.dev,hq] at he
  have hd : -(0.1632*q x) ≤ q (synth f x) - q x := by
    exact (abs_le.mp (le_of_sq_le_sq (by rw [sq_abs,mul_pow]; exact he)
      (mul_nonneg (by norm_num) (q_nonneg _)))).1
  linarith only [hd,q_nonneg x]

theorem Balanced.spread (a : Balanced f t) : q (traceFree (synth f)) ≤ 546/1000 := by
  rw [traceFree_norm]
  linarith only [a.frob,sq_nonneg (Frame.traceH (synth f))]

theorem Balanced.window (a : Balanced f t) : MetricWindow (synth f) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,a.spectral⟩
  · rw [a.traceH]; linarith only [a.trace_bound]
  · linarith only [a.spread]
  · linarith only [a.frob]
  · linarith only [a.budget]
  · intro i; rw [a.dev]; linarith only [a.lower i]
  intro i; rw [a.dev]; linarith only [a.upper i]

open Real

theorem Balanced.index_bounds (a : Balanced f t) {L : Submodule ℤ Space} {ρ : ℝ}
    (h : DensityData L ρ) :
    6144 < 8192*ρ*|LinearMap.det (synth f)| ∧ 8192*ρ*|LinearMap.det (synth f)| < 10240 := by
  obtain ⟨b,r,hb⟩ := gram_decomp (synth f)
  have ht := log_le_sub_one_of_pos (hb.det_pos a.window)
  have hh := log_support a.window
  rw [a.traceH] at hh
  have hd : 0.885 < |LinearMap.det (synth f)| := by
    linarith only [hh,ht,a.trace_pos,a.frob]
  have hu := det_upper a.window (u := 0.1632) (by norm_num)
    (by rw [a.traceH]; exact a.trace_bound)
  constructor
  · linarith only [hd,mul_lt_mul_of_pos_right h.lower (hb.det_pos a.window)]
  linarith only [hu,mul_le_mul_of_nonneg_right h.upper (hb.det_pos a.window).le]

end
end Leech24.Extraction.Flexible
