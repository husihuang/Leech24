import Leech24.ThetaPoint
import Leech24.SelectedSum

/-!
# An endpoint test for a selected representative in the intermediate lattice
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

/-- The mark agrees with the old weight below eight. Above eight there is
only a short interval in which a nonzero mark is possible. -/
structure Allowed (x m : ℝ) : Prop where
  cases : m = 0 ∨ m = 1
  below : x < 8 → m = 1
  cutoff : m ≠ 0 → x ≤ 8.000004

theorem Allowed.of_mark {L : Submodule ℤ Space} [DiscreteTopology L]
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    {v : Space} (hv : v ∈ L) (hn : v ≠ 0) :
    Allowed (q v) (Selection.mark L v) :=
  ⟨Selection.mark_cases _ _, Selection.short hm hv hn, Selection.upper hc hv⟩

namespace Recipe
variable {R : Recipe}

structure Extended (R : Recipe) (A : PairData) : Prop extends Verified R A where
  edge : ∀ {x : ℝ}, 8 ≤ x → x ≤ 8.000004 →
    phi A.primal (x/R.b) + (R.z:ℝ) + psi x R.l ≤ 0

theorem Verified.extend (h : R.Verified A) (hz : R.z ≤ 0) : R.Extended A := by
  refine ⟨h,fun {x} hl _ => ?_⟩
  linarith only [h.high_bound hl,show (R.z:ℝ) ≤ 0 by exact_mod_cast hz]

def endPoint (R : Recipe) : ℚ := 8.000004/R.b

theorem Verified.extend_test (h : R.Verified A) (ht : R.Segment A R.z R.high R.endPoint) :
    R.Extended A := by
  refine ⟨h,fun {x} hl hu => ?_⟩
  exact h.segment ht (by simpa [high] using div_le_div_of_nonneg_right hl h.pos.le)
    (by simpa [endPoint] using div_le_div_of_nonneg_right hu h.pos.le)

theorem Extended.marked (h : R.Extended A) {m : ℝ} (hl : 4 ≤ x) (hm : Allowed x m) :
    phi A.primal (x/R.b) + (R.z:ℝ)*m + (R.v:ℝ)*shortWeight x + psi x R.l ≤ 0 := by
  rcases lt_or_ge x 8 with hs|hs
  · have he : weight x = m := by
      rw [weight,if_neg (by linarith : x ≠ 0),if_pos hs,hm.below hs]
    rw [← he]; exact h.toVerified.point hl
  rw [shortWeight,if_neg (by rintro ⟨_,he⟩; linarith : ¬(0 < x ∧ x < 16/3)),mul_zero,add_zero]
  rcases hm.cases with h₀|h₁
  · rw [h₀,mul_zero,add_zero]; exact h.toVerified.high_bound hs
  rw [h₁,mul_one]
  exact h.edge hs (hm.cutoff (by rw [h₁]; norm_num))

end Recipe

end
end Leech24.Auxiliary
