import Leech24.ThetaHalving

/-!
# Controlling the entire Gaussian tail without an annulus count
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Frame Extraction Intermediate Laguerre
open Real (pi exp)
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
variable {s : ℝ}

theorem theta_two (hs : 0 < s) (hm : ∀ x ∈ L, x ≠ 0 → 13 ≤ s/2*q x) :
    thetaReal L s ≤ 2 := by
  have h₁ := theta_half L hs
  have he : HasSum (fun v : L => if v = 0 then (1:ℝ) else 0) 1 := hasSum_ite_eq _ _
  have hh := he.add ((exp_sum L (half_pos hs)).hasSum.mul_left (1/8192:ℝ))
  have h : thetaReal L s ≤ 1 + 1/8192 * thetaReal L (s/2) := by
    apply hasSum_le _ (exp_sum L hs).hasSum hh
    intro v
    split
    next hv => subst v; norm_num
    next hv =>
      rw [zero_add,show -s*q v.val = -(s/2*q v.val) + -(s/2)*q v.val by ring,
        Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact exp_small _ (hm _ v.property (fun h => hv (Subtype.ext h)))
  linarith only [h,h₁]

theorem theta_quarter (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    thetaReal L (1/4) ≤ rho L * (4*pi)^12 * 2 := by
  have hπ := Real.pi_pos
  have hρ := rho_pos L
  rw [real_poisson L (by norm_num : (0:ℝ) < 1/4),show pi/(1/4) = 4*pi by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply theta_two (by positivity)
  intro x hx hn
  have ht := dual_minimum (by simp [Space,Ax]) hm hc (recip_iff.mp hx) hn
  have hb : (3:ℝ)^2 ≤ pi^2 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le _
  have hd : (3:ℝ)^2/(1/4)/2 ≤ pi^2/(1/4)/2 := by linarith
  exact le_trans (by norm_num : (13:ℝ) ≤ 3^2/(1/4)/2 * 2.56)
    (mul_le_mul hd ht.le (by norm_num) (by positivity))

end
end Leech24.Radial
