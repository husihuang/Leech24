import Leech24.WeightedPoint
import Leech24.SpectrumBounds
import Leech24.VerifiedDensity

/-!
# All radii in the lower Gaussian comparison
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

variable {G : List Tone} {p : Plan} {A : PairData} {w : ℕ} {c : ℚ}

namespace WindowFit

open Frame Extraction Angle Laguerre Spectrum
open Real (pi exp exp_pos exp_zero)
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

theorem outside (h : WindowFit p A G c) (hv : Spectrum.Valid G) (hx : 48 ≤ x) :
    phi A.primal x + p.cost x + (c:ℝ)*radialW x ≤
      gstar G x + (tail G:ℝ) * exp (-(1/4)*x) := by
  have hl : A.P x ≤ 0 := by simpa using h.pair.upper x (by simpa using hx)
  have hp : phi A.primal x ≤ 0 := by
    rw [h.pair.toValid.phi]
    exact mul_nonpos_of_nonpos_of_nonneg hl (exp_pos _).le
  have hw : radialW x = 0 := by
    simp [radialW,radialWeight,weight,show x ≠ 8 by linarith,show ¬ x < 8 by linarith]
  rw [hw,mul_zero,Plan.at_ten h.valid (by linarith)]
  linarith only [hp,abs_le.mp (hv.tail_le hx)]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem on_lattice (h : WindowFit p A G c) (hv : Spectrum.Valid G)
    (hm : MinSq (L : Set Space) 4) (hg : Switch.Gap L p.gap) (v : L) :
    phi A.primal (q v.val) + p.cost (q v.val) + (c:ℝ)*radialW (q v.val) ≤
      gstar G (q v.val) + (tail G:ℝ)*exp (-(1/4)*q v.val) +
      if v = 0 then A.P 0 - (offset G:ℝ) else 0 := by
  split
  next h₀ =>
    subst v
    simp only [ZeroMemClass.coe_zero,q_zero,phi_zero,h.pair.toValid.left0,
      Plan.at_zero h.valid,radialW,radialWeight,weight,if_true,zero_mul,mul_zero,exp_zero,mul_one]
    linarith only [hv.offset_le,hv.tail_nonneg]
  next h₀ =>
    rw [add_zero]
    rcases le_total (q v.val) 48 with hu|hu
    · have hl := hm _ v.property (fun he => h₀ (Subtype.ext he))
      exact (h.point hl hu (hg _ v.property)).trans (le_add_of_nonneg_right
        (mul_nonneg hv.tail_nonneg (exp_pos _).le))
    exact h.outside hv hu

end WindowFit
end
end Leech24.Radial
