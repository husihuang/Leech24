import Leech24.MarkedSite
import Leech24.LowerCertificate

/-!
# A uniform loss of 0.0012 after multiplication by the angular coefficient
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

namespace WindowFit

theorem marked_aggregate (h : WindowFit p A G c) (hv : Spectrum.Valid G)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L p.gap) (hk : p.EitherGap) :
    (∑' v : L, phi A.primal (q v.val)) + (p.k:ℝ)*33554430 + c*Lifted.mass L ≤
      Spectrum.value G L + (tail G:ℝ)*thetaReal L (1/4) +
      (A.P 0 - (offset G:ℝ)) := by
  obtain ⟨y,hy,hys⟩ := Plan.marked_total h.valid hm (hk.thin hc hg) hg
  have hs : Summable (fun v : L => phi A.primal (q v.val)) := by
    simpa using phi_sum L A.primal one_pos
  have hw := Lifted.trim_sum L
  have ht : HasSum (fun v : L => exp (-(1/4)*q v.val)) (thetaReal L (1/4)) :=
    (exp_sum L (by norm_num : (0:ℝ)<1/4)).hasSum
  have ho : HasSum (fun v : L => if v = 0 then A.P 0-(offset G:ℝ) else 0)
      (A.P 0 - (offset G:ℝ)) := hasSum_ite_eq _ _
  apply le_trans (add_le_add (add_le_add le_rfl hy) le_rfl)
  exact hasSum_le (h.marked_site hv hm hc hg hk)
    ((hs.hasSum.add hys).add (hw.mul_left (c:ℝ)))
    (((hv.hasSum L).add (ht.mul_left (tail G:ℝ))).add ho)

theorem marked_eq32 (h : WindowFit p A G c) (hv : Spectrum.Valid G)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L p.gap) (hk : p.EitherGap) (hh : 0 ≤ A.H 0)
    {a b : ℝ} (ht : a-b*rho L ≤ Lifted.mass L) :
    (offset G:ℝ) - A.P 0 + p.k*33554430 + c*a +
      rho L*(A.H 0 - c*b - (tail G:ℝ)*(4*p₁)^12*2) ≤ Spectrum.value G L := by
  have hs := A.paired.near_density L hm hc
    (fun x hx => h.pair.lower x (by norm_num at hx ⊢; exact hx))
    (by rw [h.pair.toValid.right0]; exact hh)
  rw [h.pair.toValid.right0] at hs
  have hp := marked_theta_quarter hm hc
  have hu : thetaReal L (1/4) ≤ rho L * (4*p₁)^12 * 2 := by
    refine hp.trans ?_
    have hπ := Real.pi_pos
    have hr := rho_pos L
    gcongr
    exact upper_pi
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ (c:ℝ) by exact_mod_cast h.pos.le)
  linarith only [hs,he,h.marked_aggregate hv hm hc hg hk,mul_le_mul_of_nonneg_left hu hv.tail_nonneg]


end WindowFit

variable {m : Slope} {b : ℕ}

theorem Slope.marked_bound (ht : m.test = true)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) :
    (m.alpha:ℝ) - (m.beta+0.002)*rho L ≤ Lifted.mass L := by
  have hr := rho_pos L
  have hv := (le_div_iff₀ hr).mpr (Slope.from_test ht hr)
  linarith only [hv,Lifted.mass_lower hm hc]

theorem LowerData.exact_loss (h : LowerData p A G c m b) (hf : WindowFit p A G c)
    (ht : m.test = true) (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L p.gap) (hk : p.EitherGap) :
    (b:ℝ)/100000 - 0.002*c ≤ Spectrum.value G L / rho L := by
  have hr := rho_pos L
  rw [le_div_iff₀ hr]
  have hu := hf.marked_eq32 h.valid hm hc hg hk h.positive.le (Slope.marked_bound ht hm hc)
  linarith only [h.intercept,hu,mul_le_mul_of_nonneg_left h.limit hr.le]

theorem LowerData.marked_bound (h : LowerData p A G c m b) (hf : WindowFit p A G c)
    (ht : m.test = true) (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L p.gap) (hk : p.EitherGap) (hx : c ≤ 3/5) :
    (b:ℝ)/100000 - 0.0012 ≤ Spectrum.value G L / rho L := by
  have hl : (c:ℝ) ≤ 3/5 := by simpa using (Rat.cast_le (K := ℝ)).mpr hx
  linarith only [hl,h.exact_loss hf ht hm hc hg hk]

end
end Leech24.Radial
