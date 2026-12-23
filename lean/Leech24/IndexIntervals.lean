import Leech24.RadialGap

/-!
# The seven subintervals used to control the index
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {L : Submodule ℤ Space} {s ρ : ℝ}
variable {f : Ax → Space} {t : Ax → ℝ}

theorem Prepared.index_step (a : Prepared f t s) {d U B : ℝ}
    (hd : s ≤ d) (hd' : d ≤ 1/100) (hu : 0 < U) (hu' : U ≤ 1)
    (hc : 4*d*(23+U+d) < (U+24*d)^2) (hr : ρ ≤ B) (hp : 0 ≤ B)
    (hb : B*(1+U/24)^12 < 5/4) : ρ*|LinearMap.det (synth f)| < 5/4 := by
  have hh := a.trace_cap hd hd' hu hu' hc
  have he := det_upper a.window hu.le (by rw [a.traceH]; exact hh.le)
  exact lt_of_le_of_lt (mul_le_mul hr he (abs_nonneg _) hp) hb

theorem Prepared.index_upper (a : Prepared f t s) (h : DensityData L ρ)
    (hg : Switch.Gap L (8*s)) : ρ*|LinearMap.det (synth f)| < 5/4 := by
  rcases le_total (8*s) (20/1000) with ht|hl20
  · apply a.index_step (d := 20/8000) (U := 42401/100000) (by linarith only [ht]) _ _ _ _ h.upper <;> norm_num
  rcases le_total (8*s) (30/1000) with ht|hl30
  · apply a.index_step (d := 30/8000) (U := 50382/100000) (by linarith only [ht]) _ _ _ _ (h.at20 (narrow hg hl20)) <;> norm_num
  rcases le_total (8*s) (40/1000) with ht|hl40
  · apply a.index_step (d := 40/8000) (U := 56661/100000) (by linarith only [ht]) _ _ _ _ (h.at30 (narrow hg hl30)) <;> norm_num
  rcases le_total (8*s) (50/1000) with ht|hl50
  · apply a.index_step (d := 50/8000) (U := 61852/100000) (by linarith only [ht]) _ _ _ _ (h.at40 (narrow hg hl40)) <;> norm_num
  rcases le_total (8*s) (60/1000) with ht|hl60
  · apply a.index_step (d := 60/8000) (U := 66268/100000) (by linarith only [ht]) _ _ _ _ (h.at50 (narrow hg hl50)) <;> norm_num
  rcases le_total (8*s) (70/1000) with ht|hl70
  · apply a.index_step (d := 70/8000) (U := 70096/100000) (by linarith only [ht]) _ _ _ _ (h.at60 (narrow hg hl60)) <;> norm_num
  apply a.index_step (d := 80/8000) (U := 73457/100000) (by linarith only [a.small]) _ _ _ _ (h.at70 (narrow hg hl70)) <;> norm_num

theorem Prepared.index_bounds (a : Prepared f t s) (h : DensityData L ρ)
    (hg : Switch.Gap L (8*s)) :
    6144 < 8192*ρ*|LinearMap.det (synth f)| ∧ 8192*ρ*|LinearMap.det (synth f)| < 10240 := by
  have hh := mul_lt_mul_of_pos_right h.lower (show 0 < |LinearMap.det (synth f)|
    by linarith only [a.det_lower])
  constructor <;> linarith only [hh,a.det_lower,a.index_upper h hg]

end
end Leech24.Extraction
