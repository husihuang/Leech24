import Leech24.WeightedCredit
import Leech24.EdgeCheck

/-!
# Application of the squared edge test to the lower estimate
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

variable {G : List Tone} {p : Plan} {A : PairData} {w : ℕ} {c : ℚ}

namespace Band

def weightedTest (p : Plan) (A : PairData) (G : List Tone) (c : ℚ)
    (w W : ℕ) (B : Band) :=
  B.bounds p && mixCheck B G && Form.unitTest (B.creditForm p A G) w &&
    (!B.s || Edge.check B c (B.creditForm p A G) B.denForm W)

def edgeSide (c : ℚ) (s : Bool) (d : ℝ) :=
  if s then (c:ℝ)*Angle.rate*Angle.edgeCost (axis s d) else 0

def Weighted (p : Plan) (A : PairData) (G : List Tone) (c : ℚ) (s : Bool) (d : ℝ) :=
  A.P (axis s d)*Real.exp (-(p₀*axis s d)) + p.side s d + edgeSide c s d ≤ gstar G (axis s d)

variable {W : ℕ}
theorem weighted_ok (hp : p.Valid) (hc : weightedTest p A G c w W B = true)
    {d : ℝ} (hn : 0 ≤ d) (hx : 4 ≤ axis B.s d) (hb : InBand p.gap B.a B.b d) :
    Weighted p A G c B.s d := by
  simp only [weightedTest,Bool.and_eq_true,Bool.or_eq_true] at hc
  have hv := hc.1.1.1
  rw [bounds,Bool.and_eq_true] at hv
  obtain ⟨t,ht,hd⟩ := covers hb.lo hb.hi (guard_iff.mp hv.1).1 B.s
  change B.dist t = d at hd
  subst d
  have hl := Form.on_unit (B.credit_ok p A G) (B.credit_cont p A G) hc.1.2 ht
  obtain ⟨hpos,hu⟩ := credit_le (A := A) hp hc.1.1.1 hc.1.1.2 hn hb ht
  have hed : B.den t * Real.exp (p₀*B.x t) * edgeSide c B.s (B.dist t) ≤ B.credit p A G t := by
    rw [edgeSide]
    split
    next hs =>
      have hh : B.x t ≤ 8 := by rw [Band.x,axis,if_pos hs]; linarith
      have hc' := hc.2.resolve_left (by simp [hs])
      rw [mul_right_comm]
      exact Edge.check_ok (B.credit_ok p A G) B.den_ok (B.credit_cont p A G) B.cont_den hc' hb ht hx hh hl
    next => simpa using hl
  have h := le_of_mul_le_mul_left (hed.trans hu) (mul_pos hpos (Real.exp_pos _))
  unfold Weighted
  unfold Band.x at h
  linarith only [h]

end Band
end
end Leech24.Radial
