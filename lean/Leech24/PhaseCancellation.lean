import Leech24.PhaseWitness

/-!
# Strict cancellation in the second Poisson transform
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

open Representatives

def signedTerm (u : lifts.gamma) :=
  if phase ⟪k₀.val,u.val⟫ = 1 then massTerm u else -massTerm u

theorem nonneg (u : lifts.gamma) : 0 ≤ massTerm u := by
  unfold massTerm restricted
  split
  · exact (primal_pos _ _ _).le
  exact le_rfl

theorem signed_eq (u : lifts.gamma) :
    (signedTerm u : ℂ) = (massTerm u : ℂ) * phase ⟪k₀.val,u.val⟫ := by
  rcases binary_phase u with he|he <;> norm_num [signedTerm,he]

theorem abs_signed (u : lifts.gamma) : |signedTerm u| = massTerm u := by
  unfold signedTerm
  split <;> simp only [abs_neg, abs_of_nonneg (nonneg _)]

theorem converges : Summable massTerm ∧ Summable signedTerm := by
  obtain ⟨_,hB,_⟩ := volume_gamma
  have h : Summable massTerm := restricted_sum hB positive lattice
  refine ⟨h,h.of_norm_bounded (fun u => ?_)⟩
  rw [Real.norm_eq_abs,abs_signed]

theorem strict_cancellation : |∑' u, signedTerm u| < thetaK lattice lifts coord Z := by
  obtain ⟨hm,hs⟩ := converges
  change |∑' u, signedTerm u| < ∑' u, massTerm u
  have hi (u : lifts.gamma) := abs_le.mp (abs_signed u).le
  rw [abs_lt,← tsum_neg]
  constructor
  · refine Summable.tsum_lt_tsum (i := u₀) (fun u => (hi u).1) ?_ hm.neg hs
    rw [signedTerm,if_pos at_zero.2]
    exact neg_lt_self at_zero.1
  refine Summable.tsum_lt_tsum (i := u₁) (fun u => (hi u).2) ?_ hs hm
  rw [signedTerm,if_neg (by rw [negative];norm_num)]
  exact neg_lt_self at_witness.1

def secondSum (k : Space) := ∑ x, ∑' u, reps.after k (primalWeight coord Z) x u

theorem sum_formula (k : Space) (f : lifts.gamma → ℝ) (hf : Summable f)
    (h : ∀ u, (f u : ℂ) = (massTerm u : ℂ) * phase ⟪k,u.val⟫) :
    secondSum k = 48 * ((∑' u, f u : ℝ) : ℂ) := by
  obtain ⟨_,hB,_⟩ := volume_gamma
  have hu := hasSum_sum (s := univ)
    (fun x _ => (after_sum hB positive reps k x).hasSum)
  refine hu.unique (((Complex.hasSum_ofReal.mpr hf.hasSum).mul_left 48).congr_fun ?_)
  intro u
  rw [transversal.toPresents.collect grid_even,count.1,h,← mul_assoc]
  norm_num [massTerm]

theorem with_frequency :
    secondSum k₀.val = 48 * ((∑' u, signedTerm u : ℝ) : ℂ) :=
  sum_formula _ _ converges.2 signed_eq

theorem without_frequency :
    secondSum 0 = 48 * (thetaK lattice lifts coord Z : ℂ) :=
  sum_formula 0 massTerm converges.1 (by intro;simp)

theorem strict_support :
    ‖secondSum k₀.val‖ < 48 * thetaK lattice lifts coord Z := by
  rw [with_frequency,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  exact strict_cancellation

theorem missing_frequency : ‖secondSum k₀.val‖ < ‖secondSum 0‖ := by
  rw [without_frequency,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (thetaK_nonneg _ _ _ _)]
  simpa using strict_support

end
end Leech24.PhaseTest
