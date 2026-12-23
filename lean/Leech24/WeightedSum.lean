import Leech24.WeightedAll

/-!
# Equation (32) with an explicit rational tail coefficient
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
open Real (pi exp)
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

theorem aggregate (h : WindowFit p A G c) (hv : Spectrum.Valid G)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (hg : Switch.Gap L p.gap) :
    (∑' v : L, phi A.primal (q v.val)) + (p.k:ℝ)*33554430 + c*edgeMass L ≤
      Spectrum.value G L + (tail G:ℝ)*thetaReal L (1/4) +
      (A.P 0 - (offset G:ℝ)) := by
  obtain ⟨y,hy,hys⟩ := Plan.total h.valid hm hc hg
  have hs : Summable (fun v : L => phi A.primal (q v.val)) := by
    simpa using phi_sum L A.primal one_pos
  have hw : HasSum (fun v : L => radialW (q v.val)) (edgeMass L) :=
    ((radial_summable L).mul_left _).hasSum
  have ht : HasSum (fun v : L => exp (-(1/4)*q v.val)) (thetaReal L (1/4)) :=
    (exp_sum L (by norm_num : (0:ℝ)<1/4)).hasSum
  have ho : HasSum (fun v : L => if v = 0 then A.P 0-(offset G:ℝ) else 0)
      (A.P 0 - (offset G:ℝ)) := hasSum_ite_eq _ _
  apply le_trans (add_le_add (add_le_add le_rfl hy) le_rfl)
  exact hasSum_le (h.on_lattice hv hm hg)
    ((hs.hasSum.add hys).add (hw.mul_left (c:ℝ)))
    (((hv.hasSum L).add (ht.mul_left (tail G:ℝ))).add ho)

theorem eq32 (h : WindowFit p A G c) (hv : Spectrum.Valid G)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (hg : Switch.Gap L p.gap) (hh : 0 ≤ A.H 0)
    {a b : ℝ} (ht : a-b*rho L ≤ edgeMass L) :
    (offset G:ℝ) - A.P 0 + p.k*33554430 + c*a +
      rho L*(A.H 0 - c*b - (tail G:ℝ)*(4*p₁)^12*2) ≤ Spectrum.value G L := by
  have hs := A.paired.density L hm hc
    (fun x hx => h.pair.lower x (by norm_num at hx ⊢; exact hx))
    (by rw [h.pair.toValid.right0]; exact hh)
  rw [h.pair.toValid.right0] at hs
  have hp := theta_quarter hm hc
  have hu : thetaReal L (1/4) ≤ rho L * (4*p₁)^12 * 2 := by
    refine hp.trans ?_
    have hπ := Real.pi_pos
    have hr := rho_pos L
    gcongr
    exact upper_pi
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ (c:ℝ) by exact_mod_cast h.pos.le)
  linarith only [hs,he,h.aggregate hv hm hc hg,mul_le_mul_of_nonneg_left hu hv.tail_nonneg]

end WindowFit
end
end Leech24.Radial
