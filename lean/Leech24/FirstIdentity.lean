import Leech24.Coordinates
import Leech24.Cosets

/-!
# The first Poisson identity (21)

The original quadratic form has diagonal parameters zᵢ − 2πi in the
orthonormal coordinates. The lattice D need only be even and have
the stated volume. The translate, modulation and changes of variables
are explicit. There is no Fourier identity among the hypotheses.
-/
namespace Leech24
noncomputable section
open Gaussian Coordinates
open Real (pi)
open Complex (I)
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Fintype ι]
variable {C : Coordinates V ι} {A : Change ι} {z : ι → ℂ}
variable {D N : Submodule ℤ V} {G X : Type*} [AddCommGroup G] [AddCommGroup X]
variable {T : TwoLifts D G} {R : Representatives T X}

def unshift (z : ι → ℂ) (i : ι) := z i - 2 * pi * I

omit [Fintype ι] in
theorem good_unshift (hz : good z) : good (unshift z) := by
  intro i
  simpa [unshift, Complex.mul_re, Complex.mul_im] using hz i

theorem Coordinates.q_eq (C : Coordinates V ι) (v : V) :
    q v = ∑ i, (C.coord v i) ^ 2 := by
  rw [q, ← real_inner_self_eq_norm_sq, ← C.pair]
  simp only [dotProduct, sq]

theorem unshift_phase (C : Coordinates V ι) (z : ι → ℂ) (v : V) :
    gauss (unshift z) (C.coord v) = phase (q v) * gauss z (C.coord v) := by
  simp only [phase, C.q_eq, Complex.ofReal_sum, Finset.sum_mul,
    Complex.exp_sum, gauss, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.exp_add]
  congr 1
  unfold unshift
  push_cast
  ring

theorem coset_wave (C : Coordinates V ι) (z : ι → ℂ) (he : EvenSq (D : Set V))
    (u : D) (x : V) :
    gauss (unshift z) (C.coord (u.val + x)) =
      phase (-q x) * wave z (C.coord (x + x)) (C.coord (u.val + x)) := by
  have hu : u.val + x - x ∈ D := by rw [add_sub_cancel_right]; exact u.property
  rw [unshift_phase, modulate he hu, wave, C.pair, inner_add_left, two_mul]
  ring

def thetaCoset (C : Coordinates V ι) (z : ι → ℂ) (D : Submodule ℤ V) (x : V) :=
  ∑' u : D, gauss (unshift z) (C.coord (u.val + x))

def theta (C : Coordinates V ι) (z : ι → ℂ) (N : Submodule ℤ V) :=
  ∑' u : N, gauss (unshift z) (C.coord u.val)

def dualWeight (C : Coordinates V ι) (z : ι → ℂ) (v : V) := gauss (dual z) (C.coord v)

theorem coset_hasSum (e : C.Enumerates A (D : Set V)) (hz : good z) (x : V) :
    HasSum (fun u : D => gauss (unshift z) (C.coord (u.val + x))) (thetaCoset C z D x) := by
  have hs := e.summable (good_unshift hz) (-x)
  simp only [sub_neg_eq_add] at hs
  exact hs.hasSum

/-- Formula (21) on one coset. -/
theorem poisson_coset (e : C.Enumerates A (D : Set V)) (he : EvenSq (D : Set V))
    (hz : good z) (x : V) :
    HasSum (fun k : Frequencies D =>
      ((volumeFactor A : ℂ)⁻¹ * prefactor z) *
        (fourierPhase x k.val * dualWeight C z (k.val - (x + x))))
      (thetaCoset C z D x) := by
  have h := (e.gaussian hz x (x + x)).mul_left (phase (-q x))
  have ht : thetaCoset C z D x = phase (-q x) *
      ∑' u : D, wave z (C.coord (x + x)) (C.coord (u.val + x)) := by
    unfold thetaCoset
    simp_rw [fun u => coset_wave C z he u x, tsum_mul_left]
  rw [ht]
  refine h.congr_fun ?_
  intro k
  change _ = phase (-q x) * (((volumeFactor A : ℂ)⁻¹ * prefactor z) *
    (phase ⟪k.val, x⟫ * gauss (dual z) (C.coord (k.val - (x + x)))))
  rw [fourierPhase, sub_eq_add_neg, phase_add, real_inner_comm k.val x, dualWeight]
  ring

theorem good_prefactor_ne (hz : good z) : prefactor z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hn := div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (hz.ne i)
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl hn)

namespace Representatives
variable [Fintype X]

theorem Transversal.theta_sum (p : R.Transversal N) (e : C.Enumerates A (D : Set V))
    (hz : good z) :
    HasSum (fun v : N => gauss (unshift z) (C.coord v.val))
      (∑ x, thetaCoset C z D (R.rep x)) :=
  p.sum (f := fun v => gauss (unshift z) (C.coord v)) (fun x => coset_hasSum e hz (R.rep x))

theorem first_full (p : R.Transversal N) (e : C.Enumerates A (D : Set V))
    (he : EvenSq (D : Set V)) (hz : good z) :
    HasSum (fun u => ((volumeFactor A : ℂ)⁻¹ * prefactor z) * R.term (dualWeight C z) u)
      (theta C z N) := by
  have hh : theta C z N = ∑ x, thetaCoset C z D (R.rep x) := (p.theta_sum e hz).tsum_eq
  rw [hh]
  exact sum_rows (fun x => poisson_coset e he hz (R.rep x))

/-- The first Poisson summation with the exact coefficient and branch
in dimension 24. Both underlying series converge. -/
theorem equation21 (p : R.Transversal N) (e : C.Enumerates A (D : Set V))
    (he : EvenSq (D : Set V)) (hz : good z)
    (hc : Fintype.card ι = 24) (hv : volumeFactor A = 2) :
    ∃ s : ℂ, HasSum (R.term (dualWeight C z)) s ∧
      theta C z N = (pi : ℂ) ^ 12 / (2 * rootDet z) * s := by
  let c := (volumeFactor A : ℂ)⁻¹ * prefactor z
  have cn : c ≠ 0 := mul_ne_zero
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (volumeFactor_pos A).ne')) (good_prefactor_ne hz)
  have hs : HasSum (fun u => c * R.term (dualWeight C z) u) (theta C z N) :=
    first_full p e he hz
  refine ⟨c⁻¹ * theta C z N, (hs.mul_left c⁻¹).congr_fun ?_, ?_⟩
  · intro u
    exact (inv_mul_cancel_left₀ cn _).symm
  · have heq : c = (pi : ℂ) ^ 12 / (2 * rootDet z) := by
      unfold c
      rw [hv, prefactor_even hz (n := 12) hc, Complex.ofReal_ofNat]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [← heq, mul_inv_cancel_left₀ cn]

end Representatives
end
end Leech24
