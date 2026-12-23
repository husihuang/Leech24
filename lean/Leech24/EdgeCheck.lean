import Leech24.EdgeDifference
import Leech24.PairRanges
import Leech24.BandChain

/-!
# The squared edge test implies the unsquared bound
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Edge

open Cert Angle
variable {q t : ℝ} {B : Band} {s : Bool}

open Intermediate
variable {M D : ℝ → ℝ} {mf df : ℤ → Form → Form} {w : ℕ} {c : ℚ}

def check (B : Band) (c : ℚ) (mf df : ℤ → Form → Form) (w : ℕ) :=
  splitOK B && B.waveValid wave && Form.unitTest (form B c mf df) w

theorem check_ok (hm : Form.Realizes mf M) (hd : Form.Realizes df D)
    (hm' : Continuous M) (hd' : Continuous D) (hc : check B c mf df w = true)
    {g : ℚ} (hb : InBand g B.a B.b (B.dist t)) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hl : 4 ≤ B.x t) (hu : B.x t ≤ 8) (hn : 0 ≤ M t) :
    D t*((c:ℝ)*rate*edgeCost (B.x t))*Real.exp (p₀*B.x t) ≤ M t := by
  simp only [check,Bool.and_eq_true] at hc
  have hs := hc.1.1
  have hh := Form.on_unit (realizes B c hm hd) (continuous B c hm' hd') hc.2 ht
  have hx : B.x t = 8-B.dist t := by
    rw [splitOK,Bool.and_eq_true] at hs
    rw [Band.x,axis,if_pos hs.1]
  have hv : (piece B).atQ (B.x t) = Z.atQ (B.x t)*edgeV (B.x t/4-1) := by
    rw [hx] at hl ⊢
    exact v_eval hs hb hl
  have hp : 0 < Z.atQ (B.x t) := by
    rw [z_eval]
    exact Bernstein.scale_pos (by linarith)
  exact edge_limit hl hu hp (approx_upper hc.1.2 ht) hv (u_eval _) hn hh

def one (_ : ℤ) (_ : Form) := Form.lit 1

theorem one_ok : Form.Realizes one (fun _ => 1) := fun _ => Form.one_form _

def minus (A : PairData) (B : Band) (r : ℤ) (z : Form) :=
  (A.pForm r (B.lengthForm r z)).neg

theorem minus_ok (A : PairData) (B : Band) :
    Form.Realizes (minus A B) (fun t => -A.P (B.x t)) :=
  fun h => (A.left_form (B.length_ok h)).neg

theorem neg_cont (A : PairData) (B : Band) : Continuous (fun t => -A.P (B.x t)) :=
  (((Enclose.Jet.series_continuous A.p).comp B.cont_x).div_const _).neg

end Edge
end
end Leech24.Radial
