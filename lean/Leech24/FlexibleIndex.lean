import Leech24.FlexibleSpectrum
import Leech24.FlexibleCaps
import Leech24.FrameIndex

/-!
# All metric and index bounds for the enlarged feasible box
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

variable {L : Submodule ℤ Space} {ρ : ℝ}

theorem Prepared.window (a : Prepared f t s) : MetricWindow (synth f) := by
  have hg := (a.cap_80 (by linarith only [a.small])).2
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [a.traceH]; linarith only [a.trace_global]
  · linarith only [a.spread]
  · linarith only [hg]
  · rw [a.budget_eq]; linarith only [a.trace_global,a.small]
  · intro i; rw [a.dev]; linarith only [a.width i,a.small]
  · intro i; rw [a.dev]; linarith only [a.tight i]
  intro x
  exact a.spectral x


open Real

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

theorem Prepared.index_step (a : Prepared f t s) {d U B : ℝ}
    (hd : s ≤ d) (hd' : d ≤ 1/100) (hu : 0 < U) (hu' : U ≤ 1)
    (hc : 4*room d*(23+U+d) < (U+24*d)^2) (hr : ρ ≤ B) (hp : 0 ≤ B)
    (hb : B*(1+U/24)^12 < 5/4) : ρ*|LinearMap.det (synth f)| < 5/4 := by
  have hh := a.trace_cap hd hd' hu hu' hc
  have he := det_upper a.window hu.le (by rw [a.traceH]; exact hh.le)
  exact lt_of_le_of_lt (mul_le_mul hr he (abs_nonneg _) hp) hb

theorem Prepared.index_upper (a : Prepared f t s) (h : DensityData L ρ)
    (hg : Switch.Gap L (8*s)) : ρ*|LinearMap.det (synth f)| < 5/4 := by
  rcases le_total (8*s) (20/1000) with ht|hl20
  · apply a.index_step (d := 20/8000) (U := 42411/100000) (by linarith only [ht]) _ _ _ _ h.upper <;> norm_num [room]
  rcases le_total (8*s) (30/1000) with ht|hl30
  · apply a.index_step (d := 30/8000) (U := 50392/100000) (by linarith only [ht]) _ _ _ _ (h.at20 (narrow hg hl20)) <;> norm_num [room]
  rcases le_total (8*s) (40/1000) with ht|hl40
  · apply a.index_step (d := 40/8000) (U := 56671/100000) (by linarith only [ht]) _ _ _ _ (h.at30 (narrow hg hl30)) <;> norm_num [room]
  rcases le_total (8*s) (50/1000) with ht|hl50
  · apply a.index_step (d := 50/8000) (U := 61862/100000) (by linarith only [ht]) _ _ _ _ (h.at40 (narrow hg hl40)) <;> norm_num [room]
  rcases le_total (8*s) (60/1000) with ht|hl60
  · apply a.index_step (d := 60/8000) (U := 66278/100000) (by linarith only [ht]) _ _ _ _ (h.at50 (narrow hg hl50)) <;> norm_num [room]
  rcases le_total (8*s) (70/1000) with ht|hl70
  · apply a.index_step (d := 70/8000) (U := 70106/100000) (by linarith only [ht]) _ _ _ _ (h.at60 (narrow hg hl60)) <;> norm_num [room]
  apply a.index_step (d := 80/8000) (U := 73467/100000) (by linarith only [a.small]) _ _ _ _ (h.at70 (narrow hg hl70)) <;> norm_num [room]

theorem Prepared.index_bounds (a : Prepared f t s) (h : DensityData L ρ)
    (hg : Switch.Gap L (8*s)) :
    6144 < 8192*ρ*|LinearMap.det (synth f)| ∧ 8192*ρ*|LinearMap.det (synth f)| < 10240 := by
  have hh := mul_lt_mul_of_pos_right h.lower (show 0 < |LinearMap.det (synth f)|
    by linarith only [a.det_lower])
  constructor <;> linarith only [hh,a.det_lower,a.index_upper h hg]

end
end Leech24.Extraction.Flexible
