import Leech24.EightMeans

/-!
# Consequences of the covering hypothesis for all eight rows
-/
namespace Leech24.SpectrumGrid
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Rigidity Cycles Symmetry Finset
variable {T : Space ≃L[ℝ] Space} {S : Strain T}
variable {d : Ax → ℝ} {h ε A K V U B C J : ℝ}

theorem all_reached (hb : Bottom S.δ h) (hc : MarginCover S ε)
    (he : 0 ≤ ε) (hu : ε ≤ 1/20) (t : Choice) : (price t).reached S h ε := by
  cases t
  · have hm := mean_ge (D := hole7.hole) hb hc he hu limit7 hole7.metric check7
      Cert7_3.checked Cert7_3.slack
    rw [mean_p7_3,Cert7_3.level] at hm
    unfold Row.reached
    norm_num only [price,Rat.cast_div,Rat.cast_ofNat] at hm ⊢
    convert hm using 1
  · have hm := mean_ge (D := hole7.hole) hb hc he hu limit7 hole7.metric check7
      Cert7_3p8.checked Cert7_3p8.slack
    rw [mean_p7_3p8,Cert7_3p8.level] at hm
    unfold Row.reached
    norm_num only [price,Rat.cast_div,Rat.cast_ofNat] at hm ⊢
    convert hm using 1
  · have hm := mean_ge (D := hole7.hole) hb hc he hu limit7 hole7.metric check7
      Cert7_4p9.checked Cert7_4p9.slack
    rw [mean_p7_4p9,Cert7_4p9.level] at hm
    unfold Row.reached
    norm_num only [price,Rat.cast_div,Rat.cast_ofNat] at hm ⊢
    convert hm using 1
  · have hm := mean_ge (D := hole7.hole) hb hc he hu limit7 hole7.metric check7
      Cert7_6p1.checked Cert7_6p1.slack
    rw [mean_p7_6p1,Cert7_6p1.level] at hm
    unfold Row.reached
    norm_num only [price,Rat.cast_div,Rat.cast_ofNat] at hm ⊢
    convert hm using 1
  · have hm := mean_ge (D := hole9.hole) hb hc he hu limit9 hole9.metric check9
      Cert9_5.checked Cert9_5.slack
    rw [mean_p9_5,Cert9_5.level] at hm
    unfold Row.reached
    norm_num only [price,Rat.cast_div,Rat.cast_ofNat] at hm ⊢
    convert hm using 1
  · have hm := mean_ge (D := hole9.hole) hb hc he hu limit9 hole9.metric check9
      Cert9_6p75.checked Cert9_6p75.slack
    rw [mean_p9_6p75,Cert9_6p75.level] at hm
    unfold Row.reached
    norm_num only [price,Rat.cast_div,Rat.cast_ofNat] at hm ⊢
    convert hm using 1
  · have hm := mean_ge (D := hole9.hole) hb hc he hu limit9 hole9.metric check9
      Cert9_10.checked Cert9_10.slack
    rw [mean_p9_10,Cert9_10.level] at hm
    unfold Row.reached
    norm_num only [price,Rat.cast_div,Rat.cast_ofNat] at hm ⊢
    convert hm using 1
  · have hm := mean_ge (D := hole9.hole) hb hc he hu limit9 hole9.metric check9
      Cert9_18.checked Cert9_18.slack
    rw [mean_p9_18,Cert9_18.level] at hm
    unfold Row.reached
    norm_num only [price,Rat.cast_div,Rat.cast_ofNat] at hm ⊢
    convert hm using 1

end
end Leech24.SpectrumGrid
