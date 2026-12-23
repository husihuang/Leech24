import Leech24.ShiftCriterion
import Leech24.SlackTests
import Leech24.EquationC7
import Leech24.SlopeSpectrum

/-!
# The small-trace part of (F1) and the relaxed nine-cycle comparison
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset Rigidity
variable {r n : ℕ} [NeZero n] {i j k : Fin n}
  {g f p d w : Fin n → ℝ} {B ε m : ℝ}
  {v : Turn n} {M : Mask n} {F : Form} {z : Fin n → ℤ} {X : Atlas n}
  {T : Space ≃L[ℝ] Space} {S : Strain T} {A : Hole Standard.Λ (Fin r) (Fin n)}

open Symmetry

def wins (S : Strain T) (ε : ℝ) (r : Row9) :=
  r.mean.value S.δ < marginTarget 9 S.J 2.3 r.level (slack9 r) ε

theorem obstruction (h : MarginCover S ε) (he : 0 ≤ ε) (hu : ε ≤ 1/20)
    (r : Row9) : ¬ wins S ε r := by
  intro hp
  have hh : r.mean.value S.δ < averageCharge S r := by
    apply lt_av
    intro g
    have hg := transport_gram (A := hole9.hole) hole9.metric g
    refine lt_of_lt_of_le hp (le_of_not_gt fun ht => ?_)
    rw [← selected_level r] at ht
    exact (selected_checked r).eq_F2 limit9 (slack_selected r) hg he hu
      (by norm_num) S.uniform_lower ht h
  rw [equation_C7] at hh
  exact lt_irrefl _ hh

theorem small_trace (S : Strain T) (hu : traceH T.toLinearMap ≤ 24/101) :
    ¬ MarginCover S (1/20) := by
  have hj : 101 ≤ S.J := by
    rw [Strain.J,le_div_iff₀ S.pos]
    linarith only [hu,S.trace]
  have hv := charge18_tests.upper charge18_tests.hi le_rfl S.bounded S.sum_zero
    (fun i => (S.below i).le)
  intro hc
  refine obstruction hc (by norm_num) le_rfl .high ?_
  change charge18.value S.δ < marginTarget 9 _ _ 18 24 _
  unfold marginTarget
  push_cast
  exact lt_min (by linarith only [hv,charge18_ends.2]) (by linarith only [hv,charge18_ends.2,hj])

theorem eq_F1_small (S : Strain T) (hu : traceH T.toLinearMap ≤ 24/101)
    (hc : CoversSq (T '' (Standard.Λ : Set Space)) B) :
    traceH T.toLinearMap < 480*(B-2) ∧ Stability.distortion T < 720*(B-2) := by
  have hh : 2 + 1/20*S.μ < B := by
    by_contra! hn
    apply small_trace S hu
    intro x
    obtain ⟨v,hv,he⟩ := hc x
    exact ⟨v,hv,he.trans hn⟩
  constructor <;> linarith only [hh,S.trace,Simplex.equation_F1_scale S]

end
end Leech24.Cycles
