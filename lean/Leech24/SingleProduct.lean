import Leech24.FitCollection

/-!
# A single normalized spectral comparison
-/
namespace Leech24.QuadraticFit
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate
open Real (exp pi)
variable {x t : ℝ} {a f b c d τ : ℚ} {w : ℕ} {B : Band}

open Auxiliary Frame Extraction
variable {p : Param} {u : Tone} {j : ℕ} {T H : ℚ} {pairs : List (Tone × Param)} {m : ℕ}
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Decomposition L s} {C : BCode} {n ℓ : ℕ}
variable {basis : OrthonormalBasis Ax ℝ Space} {r : Ax → ℝ}

theorem normalized_positive (D : Submodule ℤ Space) (j : ℕ) {ρ : ℝ} (h : 0 < ρ) (t : ℝ) :
    0 ≤ normalized D j ρ t := by
  rw [normalized,mult_cast]
  have := real_nonneg D t
  positivity

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem Verified.approx (h : Verified j T H u p)
    (hg : Diagonalizes e.P.toLinearMap basis r)
    (hT : traceH e.P.toLinearMap ≤ (T:ℝ)) (hH : frobSq e.P.toLinearMap ≤ (H:ℝ)) :
    (∏ i, direction u.a u.f p.tau (r i)) ≤ ((Input.real (price T H p)).upper:ℝ) := by
  apply (h.fit.majorize h.a h.tau e.window hg hT hH).trans
  simpa [price] using (Input.real_bounds h.size).2

theorem Verified.estimate (h : Verified j T H u p) (hC : Choice e n ℓ C)
    (hD : Source (E L C) j (rho L)) (hj : n+ℓ = j) (hb : BookValid)
    (hg : Diagonalizes e.P.toLinearMap basis r)
    (hT : traceH e.P.toLinearMap ≤ (T:ℝ)) (hH : frobSq e.P.toLinearMap ≤ (H:ℝ)) :
    (u.w:ℝ)*amplitude L u.a u.f / rho L ≤ (contribution j T H u p:ℝ) := by
  have hv := hC.equation26 hg h.a (u.f:ℝ) h.tau
  rw [hj] at hv
  have hm := hD.transported (hb.lookup h.seed) h.ready
  have hr := rho_pos L
  have hp := p₀_pos
  have hπ := Real.pi_pos
  have hw := h.weight
  have hi := normalized_positive (E L C) j hr p.tau
  have hn : 0 ≤ (transported j p.seed p.tau:ℝ) := hi.trans hm
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hw) hr.le).trans
  rw [show (u.w:ℝ)*((pi/p₀)^12 * 2^(j/2) / 2048 * thetaReal (E L C) p.tau *
      (∏ i, direction u.a u.f p.tau (r i))) / rho L =
      (u.w:ℝ)*(pi/p₀)^12 * normalized (E L C) j (rho L) p.tau *
      (∏ i, direction u.a u.f p.tau (r i)) by rw [normalized,mult_cast]; ring]
  simp only [contribution,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,cast_piBound,Band.cast_rate]
  have hb' : 0 ≤ p₁ := hπ.le.trans upper_pi
  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hw) hm hi (by positivity))
    (h.approx hg hT hH) (Finset.prod_nonneg ?_) (by positivity)
  · gcongr; exact upper_pi
  intro i _
  exact (direction_pos (hg.pos e.window i) _ _ _).le

end
end Leech24.QuadraticFit
