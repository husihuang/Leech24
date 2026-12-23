import Leech24.VerifiedDensity
import Leech24.NearDensitySign

/-!
# The two radial upper bounds with a relaxed covering hypothesis
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Extraction Intermediate Angle Laguerre Cert Edge
variable {A : PairData} {w : ℕ} {l : List ℚ}
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

theorem near_angle_sum (ha : A.Good 4 0 0)
    (hc : fullChain (angleTest A w) true 4 0 l = true)
    {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
    (hm : MinSq (L : Set Space) 4) (hr : CoversSq (L : Set Space) 2.000001) :
    rho L * A.H 0 + (∑' v : L, radialW (Leech24.q v.val)) ≤ A.P 0 := by
  have hs : Summable (fun v : L => phi A.primal (Leech24.q v.val)) := by
    simpa using phi_sum L A.primal one_pos
  have hw : Summable (fun v : L => radialW (Leech24.q v.val)) := (radial_summable L).mul_left _
  have ht : HasSum (fun v : L => if v = 0 then A.P 0 else 0) (A.P 0) := hasSum_ite_eq _ _
  have hi : 0 ≤ A.dual.eval 0 := by simpa using ha.lower 0 (by simp)
  have hd := A.paired.near_density L hm hr (fun x hx => ha.lower x (by norm_num; linarith)) hi
  rw [ha.toValid.right0] at hd
  apply le_trans (add_le_add hd le_rfl)
  apply hasSum_le _ (hs.hasSum.add hw.hasSum) ht
  intro v
  split
  next h₀ => subst v; simp [ha.toValid.left0,radialW,radialWeight,weight]
  next h₀ =>
    exact angle_point ha hc (hm _ v.property (fun he => h₀ (Subtype.ext he)))


theorem near_angle_criterion {A : Cert.PairData} {w : ℕ} {l : List ℚ}
    (ha : A.Good 4 0 0) (hc : fullChain (angleTest A w) true 4 0 l = true)
    (ho : A.P0 ≤ 2385693/1000000 ∧ 2006623/1000000 ≤ A.H0)
    (hm : MinSq (L : Set Space) 4) (hr : CoversSq (L : Set Space) 2.000001) :
    edgeMass L ≤ 2.385693 - rho L*2.006623 := by
  have hp : A.P 0 ≤ 2.385693 := by
    rw [← A.real_P0]
    have hh := (Rat.cast_le (K := ℝ)).mpr ho.1
    norm_num at hh ⊢
    exact hh
  have hh : 2.006623 ≤ A.H 0 := by
    rw [← A.real_H0]
    have ht := (Rat.cast_le (K := ℝ)).mpr ho.2
    norm_num at ht ⊢
    exact ht
  have hs := near_angle_sum ha hc hm hr
  unfold edgeMass
  linarith only [hp,hs,mul_le_mul_of_nonneg_left hh (rho_pos L).le]

theorem near_upper_edge (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) :
    edgeMass L ≤ 2.385693 - rho L*2.006623 :=
  near_angle_criterion Cert.Angle.valid Cert.Angle.verified Cert.Angle.at_zero hm hc


open Cert.Elementary
theorem near_upper (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) :
    rho L < 1.005699 := by
  have h := (blend_paired 0 _).near_upper L hm hc (dual_sign onRight) (at_origin atZero).1
    (primal_sign onLeft) (at_origin atZero).2
  norm_num at h ⊢
  exact h

end
end Leech24.Radial
