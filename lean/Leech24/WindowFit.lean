import Leech24.WeightedTest
import Leech24.SplitChain

/-!
# From the two weighted chains to the finite comparison range
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

variable {G : List Tone} {p : Plan} {A : PairData} {w : ℕ} {c : ℚ}

variable {W : ℕ} {ls rs : List ℚ}

structure WindowFit (p : Plan) (A : PairData) (G : List Tone) (c : ℚ) : Prop where
  valid : p.Valid
  pos : 0 < c
  pair : A.Good 48 (64/25) 0
  left : ∀ d : ℝ, p.gap ≤ d → d ≤ 4 → Band.Weighted p A G c true d
  right : ∀ d : ℝ, p.gap ≤ d → d ≤ 40 → Band.Weighted p A G c false d

theorem fit_of_tests (ha : A.Good 48 (64/25) 0) (hp : p.check = true)
    (hc : 0 < c)
    (hl : fullChain (Band.weightedTest p A G c w W) true 4 p.gap ls = true)
    (hr : fullChain (Band.weightedTest p A G c w W) false 40 p.gap rs = true) :
    WindowFit p A G c := by
  have hv := Plan.check_ok hp
  have hg : 0 ≤ (p.gap:ℝ) := by exact_mod_cast hv.nonneg
  refine ⟨hv,hc,ha,?_,?_⟩
  · intro d hd hu
    obtain ⟨i,j,hij,hb⟩ := full_ok hv.nonneg hl hd (by simpa using hu)
    exact Band.weighted_ok hv hij (hg.trans hd) (by simp [axis]; linarith) hb
  · intro d hd hu
    obtain ⟨i,j,hij,hb⟩ := full_ok hv.nonneg hr hd (by simpa using hu)
    exact Band.weighted_ok hv hij (hg.trans hd) (by simp [axis]; linarith) hb

end
end Leech24.Radial
