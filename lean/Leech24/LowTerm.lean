import Leech24.CornerMax

/-!
# The coefficient of a single isotropic theta sum
-/
namespace Leech24.Isotropic
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Auxiliary
open Real (pi)
variable {t : ℝ} {u : Tone} {v r : ℚ} {xs : List Tone} {ys : List (ℚ × ℚ)}
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Decomposition L s} {C : BCode} {n ℓ : ℕ}
variable {basis : OrthonormalBasis Ax ℝ Space} {z : Ax → ℝ}

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem estimate (hg : Diagonalizes e.P.toLinearMap basis z) (hw : 0 ≤ (u.w:ℝ)) :
    2*(u.w:ℝ)*(((u.a:ℝ)^2 + (u.f:ℝ)^2)/(8*pi*p₀))^12 *
      (∏ i, fourth u.a u.f (z i)) ≤ (coef u:ℝ) := by
  have hp := p₀_pos
  have hl := e.data.trace_pos
  have hi := mean_le u hl e.data.trace_global.le
  have hv : 0 ≤ meanCap u.a u.f (tr e.t) := by unfold meanCap F; positivity
  have ha : 8*p₀^2 ≤ 8*pi*p₀ := by rw [sq,← mul_assoc]; gcongr; exact lower_pi
  simp only [coef,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_pow,Rat.cast_ofNat,Band.cast_rate]
  have hh := (isotropic_product hg u.a u.f).trans (pow_le_pow_left₀ hv hi 6)
  refine mul_le_mul ?_ hh (Finset.prod_nonneg fun i _ =>
    (fourth_pos (hg.pos e.window i) _ _).le) (by positivity)
  gcongr

theorem fits_one (h : fitsTerm u r v = true) (hC : Choice e n ℓ C)
    (hg : Diagonalizes e.P.toLinearMap basis z) :
    (u.w:ℝ)*amplitude L u.a u.f ≤
      2^((n+ℓ)/2)*(budget:ℝ)*((v:ℝ)*thetaReal (E L C) r) := by
  simp only [fitsTerm,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hw⟩,hr⟩,hh⟩ := h
  have hw' : 0 ≤ (u.w:ℝ) := by exact_mod_cast hw
  have he : scalar u.a u.f = (r:ℝ) := by simp [hr,scalar]
  have ht := hC.equation25 hg (by exact_mod_cast ha : 0 < (u.a:ℝ)) u.f
  rw [he] at ht
  have hv : (coef u:ℝ) ≤ (budget:ℝ)*v := by exact_mod_cast hh
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((estimate hg hw').trans hv)
    (show 0 ≤ (2:ℝ)^((n+ℓ)/2) by positivity)) (real_nonneg (E L C) r)
  apply (mul_le_mul_of_nonneg_left ht hw').trans
  linarith only [hi]

end
end Leech24.Isotropic
