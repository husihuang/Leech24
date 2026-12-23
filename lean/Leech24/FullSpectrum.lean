import Leech24.StripCert0
import Leech24.StripCert1
import Leech24.StripCert2
import Leech24.StripCert3
import Leech24.StripCert4
import Leech24.StripCert5

/-!
# The full parameter range in Appendices C.7 and F.3
-/
namespace Leech24.SpectrumGrid
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Rigidity Cycles Symmetry Finset
variable {T : Space ≃L[ℝ] Space} {S : Strain T}
variable {d : Ax → ℝ} {h ε A K V U B C J : ℝ}

variable {P : Row} {Y : Band} {a k x y z i j ε₀ ρ : ℚ}
variable {M : Mode}
open Extraction

def strips : List Strip :=
  [strip0,strip1,strip2,strip3,strip4,strip5,strip6,strip7,
   strip8,strip9,strip10,strip11,strip12,strip13,strip14,strip15,
   strip16,strip17,strip18,strip19,strip20,strip21,strip22,strip23]

theorem continuous_range (hr : Region S h M) : wins S h M :=
  sweep.sound hr (i := 0) (by simpa using hr.bottom.nonneg) (ss := strips) (by decide +kernel)

theorem region_exact (hb : Bottom S.δ h) (hu : S.μ ≤ 1/20)
    (hc : DeformedCover T) : Region S h .base := by
  have he : Mild S 0 := by simpa [Mild] using hc
  have ht := hb.eq_C10 hu he
  refine ⟨hb,?_,fun i => ?_⟩
  · simpa [Mode.start] using (ht 0).1
  simpa [Mode.eps] using (ht i).2

theorem region_relaxed (hb : Bottom S.δ h) (hu : S.μ ≤ 1/20)
    (hc : MarginCover S 0.01) : Region S h .relaxed := by
  refine ⟨hb,?_,fun i => ?_⟩
  · norm_num [Mode.start]; linarith only [S.eq_F3 hu hc]
  rw [show 12*(Mode.relaxed.eps:ℝ) = 0.12 by norm_num [Mode.eps]]
  exact hb.eq_F4 hu hc i

theorem full_rigidity (S : Strain T) (ht : traceH T.toLinearMap ≤ 6/5) :
    ¬ DeformedCover T := by
  intro hc
  obtain ⟨h,hb⟩ := S.bottom
  have hr := region_exact hb (by linarith only [S.trace,ht]) hc
  apply no_cover hr (continuous_range hr)
  simpa [MarginCover,Mode.eps] using hc

theorem full_margin (S : Strain T) (ht : traceH T.toLinearMap ≤ 6/5) :
    ¬ MarginCover S 0.01 := by
  intro hc
  obtain ⟨h,hb⟩ := S.bottom
  have hr := region_relaxed hb (by linarith only [S.trace,ht]) hc
  apply no_cover hr (continuous_range hr)
  rw [show (Mode.relaxed.eps:ℝ) = 0.01 by norm_num [Mode.eps]]
  exact hc

theorem full_F1 (S : Strain T) (ht : traceH T.toLinearMap ≤ 6/5)
    (hc : CoversSq (T '' (Standard.Λ : Set Space)) B) :
    traceH T.toLinearMap < 2400*(B-2) ∧ Stability.distortion T < 3600*(B-2) := by
  have hh : 2 + 0.01*S.μ < B := by
    by_contra! hn
    apply full_margin S ht
    intro x
    obtain ⟨v,hv,hv'⟩ := hc x
    exact ⟨v,hv,hv'.trans hn⟩
  constructor <;> linarith only [hh,S.trace,Simplex.equation_F1_scale S]

end
end Leech24.SpectrumGrid
