import Leech24.FirstIdentity
import Leech24.RealDual
import Leech24.FrequencyCoset

/-!
# The second Poisson identity in the two-torsion estimate

We first apply the positive Gaussian formula to Γ*, then use the
explicit equivalence for allowed frequencies. The identity is complex
until the final step. The k₀ character is left in place.
-/
namespace Leech24
noncomputable section
open Gaussian Coordinates
open Real (pi)
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Fintype ι]
variable {C : Coordinates V ι} {A : Change ι} {z : ι → ℂ} {S : Set V}
variable {D N : Submodule ℤ V} {G X : Type*} [AddCommGroup G] [AddCommGroup X]
variable {T : TwoLifts D G} {R : Representatives T X}

def primalWeight (C : Coordinates V ι) (z : ι → ℂ) (v : V) :=
  realValue (width z) (C.coord v)

theorem primal_pos (C : Coordinates V ι) (z : ι → ℂ) (v : V) :
    0 < primalWeight C z v := Real.exp_pos _

theorem primal_summable (e : C.Enumerates A S) (hz : good z) :
    Summable fun u : S => primalWeight C z u.val := by
  have h := e.summable hz.real_good (0 : V)
  simp only [sub_zero, gauss_real] at h
  exact Complex.summable_ofReal.mp h

theorem dual_summable (e : C.Enumerates A S) (hz : good z) (y : V) :
    Summable fun k : dualSet S => ‖dualWeight C z (k.val + y)‖ := by
  obtain ⟨B, h⟩ := paired_exists A
  simpa only [sub_neg_eq_add, dualWeight] using
    ((e.dual h).summable hz.dual_good (-y)).norm

/-- Poisson summation over Γ*, specialized to the matrix of real parts. -/
theorem positive_poisson (e : C.Enumerates A S) (hz : good z) (y : V) :
    HasSum (fun u : S =>
      ((volumeFactor A : ℂ) * prefactor (positiveDual z)) *
        ((primalWeight C z u.val : ℂ) * phase ⟪y, u.val⟫))
      ((∑' k : dualSet S, ‖dualWeight C z (k.val + y)‖ : ℝ) : ℂ) := by
  obtain ⟨B, h⟩ := paired_exists A
  have hp := (e.dual h).gaussian hz.positiveDual_good y 0
  rw [e.double_dual, h.volume] at hp
  simp only [wave, map_zero, zero_dotProduct, phase_zero, one_mul,
    dual_positiveDual, sub_zero, gauss_real, Complex.ofReal_inv, inv_inv] at hp
  rw [Complex.ofReal_tsum]
  simp only [dualWeight, hz.dual_norm, primalWeight]
  apply hp.congr_fun
  intro u
  rw [real_inner_comm y, mul_comm _ (phase _)]

namespace Representatives

def mass (R : Representatives T X) (C : Coordinates V ι) (z : ι → ℂ)
    (k₀ : V) (x : X) := ∑' k : dualSet T.gamma,
  ‖dualWeight C z (k.val + (k₀ - (R.rep x + R.rep x)))‖

theorem selected_sum (e : C.Enumerates A T.gamma) (hz : good z)
    (he : EvenSq (D : Set V)) (k₀ : Frequencies D) (ha : k₀ ∈ allowedSet T)
    (R : Representatives T X) (x : X) :
    HasSum (fun k : Frequencies D => R.selected (dualWeight C z) (x,k))
      (R.mass C z k₀.val x) := by
  classical
  let a := R.rep x + R.rep x
  have ht := (dual_summable e hz (k₀.val - a)).hasSum
  have hh : HasSum (fun k : dualSet T.gamma => ‖dualWeight C z (k.val + k₀.val - a)‖)
      (R.mass C z k₀.val x) :=
    ht.congr_fun fun _ => by rw [add_sub_assoc]
  have hs := sum_allowed he k₀ ha (fun v => ‖dualWeight C z (v - a)‖) hh
  exact hs.congr_fun fun k => by simp [selected, Set.indicator, allowedSet, argument, a]

theorem after_sum (e : C.Enumerates A T.gamma) (hz : good z) (R : Representatives T X)
    (k₀ : V) (x : X) : Summable (R.after k₀ (primalWeight C z) x) := by
  refine (primal_summable e hz).of_norm_bounded ?_
  intro u
  simp only [after, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (primal_pos _ _ _), le_refl]

theorem mass_eq (e : C.Enumerates A T.gamma) (hz : good z) (R : Representatives T X)
    (k₀ : V) (x : X) :
    (R.mass C z k₀ x : ℂ) = (volumeFactor A : ℂ) * prefactor (positiveDual z) *
      ∑' u : T.gamma, R.after k₀ (primalWeight C z) x u := by
  have h := (positive_poisson e hz (k₀ - (R.rep x + R.rep x))).tsum_eq.symm
  rw [tsum_mul_left] at h
  exact h

variable [Fintype X]

omit [Fintype X] in
theorem restricted_sum (e : C.Enumerates A T.gamma) (hz : good z) (N : Submodule ℤ V) :
    Summable (restricted N T (primalWeight C z)) := by
  refine (primal_summable e hz).of_norm_bounded ?_
  intro u
  have hp := primal_pos C z u.val
  unfold restricted
  split <;> simp [abs_of_pos hp, hp.le]

/-- Put the rows together. This is the second analytic input needed
by the finite character argument. -/
theorem second_full (e : C.Enumerates A T.gamma) (hz : good z)
    (he : EvenSq (D : Set V)) (k₀ : Frequencies D) (ha : k₀ ∈ allowedSet T)
    (R : Representatives T X) (hc : Fintype.card ι = 24)
    {ℓ : ℕ} (hv : volumeFactor A = 2 / (2 : ℝ) ^ ℓ) :
    ∃ (r : ℝ) (v : X → ℂ), HasSum (R.selected (dualWeight C z)) r ∧
      (∀ x, HasSum (R.after k₀.val (primalWeight C z) x) (v x)) ∧
      r = (2 / (2 : ℝ) ^ ℓ) * (Real.sqrt (∏ i, width z i) / pi ^ 12) * ‖∑ x, v x‖ := by
  let r := ∑ x, R.mass C z k₀.val x
  let v := fun x => ∑' u, R.after k₀.val (primalWeight C z) x u
  have hs : HasSum (R.selected (dualWeight C z)) r := by
    have h0 (u : X × Frequencies D) : 0 ≤ R.selected (dualWeight C z) u := by
      unfold selected
      split <;> simp
    have h₁ x := selected_sum e hz he k₀ ha R x
    have h₂ : Summable (R.selected (dualWeight C z)) :=
      (summable_prod_of_nonneg h0).mpr ⟨fun x => (h₁ x).summable, Summable.of_finite⟩
    have ht : ∑' u, R.selected (dualWeight C z) u = r := by
      rw [h₂.tsum_prod, tsum_fintype]
      exact Finset.sum_congr rfl fun x _ => (h₁ x).tsum_eq
    rw [← ht]
    exact h₂.hasSum
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _
  have heq : (r : ℂ) = (volumeFactor A : ℂ) * prefactor (positiveDual z) * ∑ x, v x := by
    unfold r v
    rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => mass_eq e hz R k₀.val x)
  refine ⟨r, v, hs, fun x => (after_sum e hz R k₀.val x).hasSum, ?_⟩
  have hn := congrArg norm heq
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (volumeFactor_pos A), hv,
    hz.prefactor_norm hc] at hn
  exact hn

end Representatives
end
end Leech24
