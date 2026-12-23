import Leech24.SecondIdentity

/-!
# Proposition on the two-torsion bound, equation (22)

Everything analytic, including both Poisson summations and absolute
convergence, is derived here from the algebraic data. The ambient
coordinates may be any orthonormal eigenbasis. The matrices A and B
enumerate D and Γ in that basis. No assumption about an allowed
frequency, or about its integral lift, is needed.
-/
namespace Leech24
noncomputable section
open Gaussian Coordinates
open Real (pi)
open Complex (I)
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Fintype ι]
variable {C : Coordinates V ι} {A B : Change ι} {z : ι → ℂ} {r : ι → ℝ}
variable {D N : Submodule ℤ V} {G X : Type*} [AddCommGroup G] [AddCommGroup X]
variable {T : TwoLifts D G} {R : Representatives T X}

def diagQ (C : Coordinates V ι) (r : ι → ℝ) (v : V) :=
  ∑ i, r i * (C.coord v i) ^ 2

def kernelTerm (C : Coordinates V ι) (r : ι → ℝ) (a f : ℝ) (v : V) :=
  Complex.exp (-((a : ℂ) - I * f) * diagQ C r v)

def oscillatoryTheta (C : Coordinates V ι) (r : ι → ℝ) (a f : ℝ) (N : Submodule ℤ V) :=
  ∑' u : N, kernelTerm C r a f u.val

theorem kernel_eq (C : Coordinates V ι) (r : ι → ℝ) (a f : ℝ) (v : V) :
    kernelTerm C r a f v = gauss (unshift (spectrum a f r)) (C.coord v) := by
  unfold kernelTerm diagQ gauss
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  unfold unshift Gaussian.spectrum
  push_cast
  ring

theorem theta_eq (C : Coordinates V ι) (r : ι → ℝ) (a f : ℝ) (N : Submodule ℤ V) :
    oscillatoryTheta C r a f N = theta C (spectrum a f r) N :=
  tsum_congr fun u => kernel_eq _ _ _ _ u.val

variable [Fintype G]
namespace TwoLifts

open scoped Classical in
def radical (T : TwoLifts D G) :=
  Finset.univ.filter fun b => ∀ c, integral (2 * ⟪T.rep b, T.rep c⟫)

theorem radical_eq (T : TwoLifts D G) (he : EvenSq (D : Set V)) {k : V} (hk : Dual D k) :
    (T.asPhase he hk).radical = T.radical := by
  classical
  ext b
  simp only [QuadraticPhase.mem_radical, T.rad_iff, radical,
    Finset.mem_filter, Finset.mem_univ, true_and]

end TwoLifts

namespace Representatives

def thetaK (N : Submodule ℤ V) (T : TwoLifts D G) (C : Coordinates V ι) (z : ι → ℂ) : ℝ :=
  ∑' u, restricted N T (primalWeight C z) u

omit [Fintype G] in
theorem thetaK_nonneg (N : Submodule ℤ V) (T : TwoLifts D G) (C : Coordinates V ι) (z : ι → ℂ) :
    0 ≤ thetaK N T C z := by
  apply tsum_nonneg
  intro u
  unfold restricted
  split
  · exact (primal_pos _ _ _).le
  · exact le_rfl

omit [Fintype G] in
theorem thetaK_hasSum (eΓ : C.Enumerates B T.gamma) (hz : good z) :
    HasSum (fun u : {u : T.gamma // Dual N (u.val + u.val)} =>
      Real.exp (-diagQ C (width z) u.val.val)) (thetaK N T C z) := by
  classical
  let K : Set T.gamma := {u | Dual N (u.val + u.val)}
  change HasSum ((fun u : T.gamma => primalWeight C z u.val) ∘ ((↑) : K → T.gamma)) _
  rw [hasSum_subtype_iff_indicator]
  exact (restricted_sum eΓ hz N).hasSum.congr_fun fun u => by
    simp [Set.indicator, K, restricted]

variable [Fintype X]

omit [Fintype G] in
theorem oscillatory_summable (p : R.Transversal N) (eD : C.Enumerates A (D : Set V))
    {a : ℝ} (ha : 0 < a) (f : ℝ) (hr : ∀ i, 0 < r i) :
    Summable fun u : N => kernelTerm C r a f u.val := by
  simp_rw [kernel_eq]
  exact (p.theta_sum eD (good_spectrum ha f hr)).summable

/-- Exact torsion bound. The algebraic cardinalities and volumes are
separated from the Fourier analysis. Neither summability nor a Poisson
identity is required as an input to this theorem. -/
theorem equation22 (p : R.Transversal N) (eD : C.Enumerates A (D : Set V))
    (eΓ : C.Enumerates B T.gamma) (he : EvenSq (D : Set V))
    (hc : Fintype.card ι = 24) (hD : volumeFactor A = 2)
    {d ℓ : ℕ} (hd : Fintype.card G = 2 ^ d) (hℓ : T.radical.card = 2 ^ ℓ)
    (hΓ : volumeFactor B = 2 / (2 : ℝ) ^ ℓ)
    (hp : (d + ℓ) % 2 = 0) {a : ℝ} (ha : 0 < a) (f : ℝ) (hr : ∀ i, 0 < r i) :
    ‖oscillatoryTheta C r a f N‖ ≤
      (Fintype.card X : ℝ) * (1 / (2 : ℝ) ^ ((d + ℓ) / 2)) *
      (‖rootDet (spectrum a f r)‖ / (a ^ 12 * Real.sqrt (∏ i, r i))) *
      thetaK N T C (spectrum a f r) := by
  classical
  let z := spectrum a f r
  have hz : good z := good_spectrum ha f hr
  have hle : ℓ ≤ d := by
    have ht : T.radical.card ≤ Fintype.card G := Finset.card_le_univ _
    rw [hd, hℓ] at ht
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht
  let l := (d - ℓ) / 2
  have hg (k : Frequencies D) : Fintype.card G =
      (T.asPhase he k.property).radical.card * 2 ^ (2 * l) := by
    rw [T.radical_eq, hℓ, hd, ← pow_add, show ℓ + 2 * l = d from by unfold l; omega]
  obtain ⟨s, hs, h₁⟩ := equation21 p eD he hz hc hD
  rw [theta_eq, show (d + ℓ) / 2 = ℓ + l from by unfold l; omega]
  have hnorm : ‖theta C z N‖ = pi ^ 12 / (2 * ‖rootDet z‖) * ‖s‖ := by
    rw [h₁, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  have hq : 0 < Real.sqrt (∏ i, r i) :=
    Real.sqrt_pos.mpr (Finset.prod_pos (fun _ _ => hr _))
  by_cases hex : ∃ k₀ : Frequencies D, k₀ ∈ allowedSet T
  · obtain ⟨k₀, hk₀⟩ := hex
    obtain ⟨b, v, hb, hv, h₂⟩ := second_full eΓ hz he k₀ hk₀ R hc hΓ
    exact torsion_bound p.toPresents he ha hz.root_pos hq (det_formula hc ha f hr)
      hg hs hb hnorm (fun x => (primal_pos C z x).le) (restricted_sum eΓ hz N).hasSum hv h₂
  · have hh : s = 0 := no_allowed he (not_exists.mp hex) hs
    rw [show theta C (spectrum a f r) N = 0 by rw [h₁, hh, mul_zero], norm_zero]
    exact mul_nonneg (by positivity) (thetaK_nonneg _ _ _ _)

end Representatives
end
end Leech24
