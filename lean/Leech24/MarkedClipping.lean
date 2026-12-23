import Leech24.MarkedAmplitude
import Leech24.Equation25
import Leech24.Equation26
import Leech24.IsotropicProduct

/-!
# Scalar and anisotropic bounds for the relaxed frame
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Flexible.Bundle L s} {B : BCode} {d ℓ : ℕ}

theorem MarkedChoice.clip (c : MarkedChoice e d ℓ B) (hg : Diagonalizes e.P.toLinearMap b r)
    (ha : 0 < a) (f : ℝ) (hτ : 0 < τ) (hz : ∀ i, 0 < z i)
    (hle : ∀ i, z i ≤ profile a f r i) (hu : ∀ i, τ ≤ pi^2/z i) :
    amplitude L a f ≤
      2*2^((d+ℓ)/2) * (pi*a/p₀)^12 * ((∏ i, fourth a f (r i)) / sqrt (∏ i, z i)) *
        thetaReal (E L B) τ := by
  have hr := hg.pos e.window
  obtain ⟨b',hb'⟩ := polar_basis hg hr
  have hp := rho_pos L
  have hc := p₀_pos
  have hv := Finset.prod_pos (s := Finset.univ) fun i _ => fourth_pos (hr i) a f
  have hz' := Finset.prod_pos (s := Finset.univ) fun i _ => hz i
  have hπ := Real.pi_pos
  have hL := ZLattice.covolume_pos L MeasureTheory.volume
  apply (c.equation24 hg hb' ha f).trans
  apply le_trans (mul_le_mul_of_nonneg_left (theta_mono (recip (E L B)) b' hz hle)
    (by positivity))
  have ht := theta_mono (E L B) b' (r := fun _ => τ) (z := fun i => pi^2/z i)
    (fun _ => hτ) hu
  rw [theta_const] at ht
  rw [real_transform _ _ hz,c.volume,relabel c.small.even]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity))
  unfold rho
  exact le_of_eq (by field_simp)


theorem MarkedChoice.equation25 (c : MarkedChoice e d ℓ B) (hg : Diagonalizes e.P.toLinearMap b r)
    (ha : 0 < a) (f : ℝ) :
    amplitude L a f ≤
      2*2^((d+ℓ)/2) * ((a^2+f^2)/(8*pi*p₀))^12 * (∏ i, fourth a f (r i)) *
        thetaReal (E L B) (scalar a f) := by
  have hs := scalar_pos ha f
  have hp := Real.pi_pos
  have hc := p₀_pos
  have ht := c.clip hg ha f hs (z := fun _ => pi^2/scalar a f)
    (fun _ => by positivity) (scalar_le ha f r)
    (fun _ => le_of_eq (div_div_cancel₀ (by positivity : pi^2 ≠ 0)).symm)
  apply ht.trans
  rw [Finset.prod_const,Finset.card_univ,show Fintype.card Ax = 12*2 by simp [Ax],
    pow_mul,Real.sqrt_sq (by positivity)]
  have he : (pi*a/p₀)^12 / (pi^2/scalar a f)^12 =
      ((a^2+f^2)/(8*pi*p₀))^12 := by
    rw [← div_pow]
    congr 1
    unfold scalar; field_simp
  rw [← he]
  exact le_of_eq (by ring)


theorem MarkedChoice.equation26 (c : MarkedChoice e d ℓ B) (hg : Diagonalizes e.P.toLinearMap b r)
    (ha : 0 < a) (f : ℝ) (ht : 0 < τ) :
    amplitude L a f ≤
      (pi/p₀)^12 * 2^((d+ℓ)/2) / 2048 * thetaReal (E L B) τ *
        (∏ i, direction a f τ (r i)) := by
  have hr := hg.pos e.window
  have hc := p₀_pos
  have hz := clipped_pos ha f ht hr
  have he := c.clip hg ha f ht hz (fun _ => min_le_left _ _) (fun i =>
    (le_div_iff₀ (hz i)).mpr (by rw [mul_comm]; exact (le_div_iff₀ ht).mp (min_le_right _ _)))
  rw [clip_product ha f ht hr] at he
  apply he.trans
  exact le_of_eq (by field_simp; ring)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem marked_isotropic_product (hg : Diagonalizes e.P.toLinearMap b r) (a f : ℝ) :
    (∏ i, fourth a f (r i)) ≤ (meanCap a f (tr e.t))^6 := by
  have ht := e.data.trace_pos
  apply product_mean (by unfold meanCap F; positivity) (hg.pos e.window)
  have hh := mean_bound hg a f e.data.spread
  change (∑ i, F a f (r i)) ≤ 24 * meanCap a f (traceH (synth e.f)) at hh
  rwa [e.data.traceH] at hh

end
end Leech24.Intermediate
