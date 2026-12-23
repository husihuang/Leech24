import Leech24.AngleUnit
import Leech24.DensityScalar

/-!
# Summing the edge majorant over the full lattice
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Edge

open Cert Angle
variable {q t : ℝ} {B : Band} {s : Bool}

open Intermediate Frame Extraction Laguerre
variable {A : PairData} {w : ℕ} {l : List ℚ}

theorem angle_point (ha : A.Good 4 0 0)
    (hc : fullChain (angleTest A w) true 4 0 l = true) (hl : 4 ≤ q) :
    phi A.primal q + radialW q ≤ 0 := by
  rw [ha.toValid.phi]
  rcases le_or_gt q 8 with hu|hu
  · have hp : weight q ≤ 1 := by unfold weight; split_ifs <;> norm_num
    have hv : radialW q ≤ rate * edgeCost q := by
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (edgeCost_nonneg _) hp) rate_pos.le
    have h := angle_bound ha hc hl hu
    have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(p₀*q))).le
    rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at hh
    linarith only [hv,hh]
  have hn : A.P q ≤ 0 := by simpa using ha.upper q (by simpa using hl)
  have hz : radialW q = 0 := by
    simp [radialW,radialWeight,weight,hu.ne',not_lt.mpr hu.le]
  rw [hz,add_zero]
  exact mul_nonpos_of_nonpos_of_nonneg hn (Real.exp_pos _).le

theorem angle_sum (ha : A.Good 4 0 0)
    (hc : fullChain (angleTest A w) true 4 0 l = true)
    {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
    (hm : MinSq (L : Set Space) 4) (hr : CoversSq (L : Set Space) 2) :
    rho L * A.H 0 + (∑' v : L, radialW (Leech24.q v.val)) ≤ A.P 0 := by
  have hs : Summable (fun v : L => phi A.primal (Leech24.q v.val)) := by
    simpa using phi_sum L A.primal one_pos
  have hw : Summable (fun v : L => radialW (Leech24.q v.val)) := (radial_summable L).mul_left _
  have ht : HasSum (fun v : L => if v = 0 then A.P 0 else 0) (A.P 0) := hasSum_ite_eq _ _
  have hi : 0 ≤ A.dual.eval 0 := by simpa using ha.lower 0 (by simp)
  have hd := A.paired.density L hm hr (fun x hx => ha.lower x (by norm_num; linarith)) hi
  rw [ha.toValid.right0] at hd
  apply le_trans (add_le_add hd le_rfl)
  apply hasSum_le _ (hs.hasSum.add hw.hasSum) ht
  intro v
  split
  next h₀ => subst v; simp [ha.toValid.left0,radialW,radialWeight,weight]
  next h₀ =>
    exact angle_point ha hc (hm _ v.property (fun he => h₀ (Subtype.ext he)))

end Edge
end
end Leech24.Radial
