import Leech24.FlexTable

/-!
# Four adjusted endpoints for the small-determinant regime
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

open Real (sqrt)
variable {z u p : Space} {t : Ax → ℝ} {σ : ℝ}
open Cycles
variable {S : Strain T} {c : ℝ}
variable {J : ℝ}

theorem margin_range10 (hl : 56 ≤ J) (hu : J ≤ 93) (h : caps d) (hd : ∑ i, d i = 0)
    (hb : ∀ i, d i ≤ 0.184*J + 12.62) : charge10.value d < marginTarget 9 J 2.3 10 15 0.01 := by
  let p := (J-56)/37
  have hp : 0 ≤ p := by unfold p; linarith
  have ht : p ≤ 1 := by unfold p; linarith
  have hh := charge10_tests.band hp ht charge10_ends.1 charge10_ends.2 h hd
    (fun i => by unfold p; linarith only [hb i,hl,hu])
  unfold p at hh
  unfold marginTarget
  push_cast
  exact lt_min (by linarith) (by linarith)

theorem margin_range18 (hl : 93 ≤ J) (hu : J ≤ 118) (h : caps d) (hd : ∑ i, d i = 0)
    (hb : ∀ i, d i ≤ 0.184*J + 12.62) : charge18.value d < marginTarget 9 J 2.3 18 24 0.01 := by
  let p := (J-93)/25
  have hp : 0 ≤ p := by unfold p; linarith
  have ht : p ≤ 1 := by unfold p; linarith
  have hh := charge18_tests.band hp ht charge18_ends.1 charge18_ends.2 h hd
    (fun i => by unfold p; linarith only [hb i,hl,hu])
  unfold p at hh
  unfold marginTarget
  push_cast
  exact lt_min (by linarith) (by linarith)

theorem margin_range_top (hl : 118 ≤ J) (h : caps d) (hd : ∑ i, d i = 0) :
    charge18.value d < marginTarget 9 J 2.3 18 24 0.01 := by
  have hh := charge18_tests.upper charge18_tests.hi le_rfl h hd (fun i => (h.single i).le)
  unfold marginTarget
  push_cast
  exact lt_min (by linarith [charge18_ends.2]) (by linarith [charge18_ends.2])


theorem Strain.no_margin (S : Strain T) (ht : traceH T.toLinearMap < 0.735)
    (he : detSmall T) : ¬ MarginCover S 0.01 := by
  intro hc
  have hl := S.cut_margin ht he hc
  have hu : S.μ ≤ 1/20 := by linarith only [S.trace,ht]
  have hb := S.flex_cap hu hc
  have ho (r) := Cycles.obstruction hc (by norm_num) (by norm_num) r
  rcases le_total S.J 93 with hv|hv
  · exact ho .low (margin_range10 hl.le hv S.bounded S.sum_zero hb)
  rcases le_total S.J 118 with hj|hj
  · exact ho .high (margin_range18 hv hj S.bounded S.sum_zero hb)
  exact ho .high (margin_range_top hj S.bounded S.sum_zero)

theorem Strain.reduced_F1 (S : Strain T) (ht : traceH T.toLinearMap < 0.735)
    (he : detSmall T) {B : ℝ} (hc : CoversSq (T '' (Standard.Λ : Set Space)) B) :
    traceH T.toLinearMap < 2400*(B-2) ∧ Stability.distortion T < 3600*(B-2) := by
  have hh : 2 + 0.01*S.μ < B := by
    by_contra! hn
    apply S.no_margin ht he
    intro x
    obtain ⟨v,hv,hv'⟩ := hc x
    exact ⟨v,hv,hv'.trans hn⟩
  constructor <;> linarith only [hh,S.trace,Simplex.equation_F1_scale S]

end
end Leech24.Rigidity
