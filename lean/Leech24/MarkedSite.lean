import Leech24.MarkedRight

/-!
# Uniform lattice-point inequality and the Gaussian tail at the relaxed radius
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

variable {G : List Tone} {p : Plan} {A : PairData} {w : ℕ} {c : ℚ}

open Frame Extraction Angle Laguerre Spectrum
open Real (pi exp exp_pos exp_zero)
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsZLattice ℝ L] in
theorem WindowFit.marked_site (h : WindowFit p A G c) (hv : Spectrum.Valid G)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L p.gap) (hk : p.EitherGap) (v : L) :
    phi A.primal (q v.val) + p.item (q v.val) (Selection.mark L v.val) +
      (c:ℝ)*Lifted.trimmed (q v.val) ≤
      gstar G (q v.val) + (tail G:ℝ)*exp (-(1/4)*q v.val) +
      if v = 0 then A.P 0 - (offset G:ℝ) else 0 := by
  have he := h.on_lattice hv hm hg v
  by_cases hw : Selection.mark L v.val = weight (q v.val)
  · rw [hw,Plan.item_weight]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Lifted.trimmed_le _)
      (show 0 ≤ (c:ℝ) by exact_mod_cast h.pos.le))).trans he
  have hn : v ≠ 0 := by intro hz; subst v; simp [weight] at hw
  have hp : v.val ≠ 0 := fun he => hn (Subtype.ext he)
  have hl : 8 ≤ q v.val := by
    by_contra! hq
    exact hw (by simp [weight,(q_pos hp).ne',hq,Selection.short hm v.property hp hq])
  have hu : q v.val ≤ 48 := by
    by_contra! hq
    have hz : Selection.mark L v.val = 0 := by
      by_contra hh
      linarith only [hq,Selection.upper hc v.property hh]
    exact hw (by simp [hz,weight,show ¬ q v.val < 8 by linarith,
      show q v.val ≠ 8 by linarith])
  have hz : p.gap = 0 := by
    by_contra hh
    have hr := lt_of_le_of_ne h.valid.nonneg (Ne.symm hh)
    exact hw (Plan.mark_eq hm (hk.thin hc hg hr) hg (by exact_mod_cast hr) v.property)
  have hb := hk.resolve_right (by rw [hz]; norm_num)
  rw [if_neg hn,add_zero]
  exact (h.marked_right hz hb.2 hl hu (Selection.mark_nonneg _ _)).trans
    (le_add_of_nonneg_right (mul_nonneg hv.tail_nonneg (exp_pos _).le))

theorem marked_theta_quarter (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) :
    thetaReal L (1/4) ≤ rho L * (4*pi)^12 * 2 := by
  have hπ := Real.pi_pos
  have hρ := rho_pos L
  rw [real_poisson L (by norm_num : (0:ℝ) < 1/4),show pi/(1/4) = 4*pi by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply theta_two (by positivity)
  intro x hx hn
  have ht := Relaxed.dual_minimum (by simp [Space,Ax]) hm hc (recip_iff.mp hx) hn
  have hb : (3:ℝ)^2 ≤ pi^2 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le _
  have hd : (3:ℝ)^2/(1/4)/2 ≤ pi^2/(1/4)/2 := by linarith
  exact le_trans (by norm_num : (13:ℝ) ≤ 3^2/(1/4)/2 * 2.56)
    (mul_le_mul hd ht.le (by norm_num) (by positivity))

end
end Leech24.Radial
