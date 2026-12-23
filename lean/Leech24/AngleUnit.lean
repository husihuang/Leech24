import Leech24.SplitChain
import Leech24.EdgeCheck

/-!
# The edge majorization on the closed interval from four to eight
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Edge

open Cert Angle
variable {q t : ℝ} {B : Band} {s : Bool}

open Intermediate
variable {A : PairData} {w : ℕ} {l : List ℚ}

def angleTest (A : PairData) (w : ℕ) (B : Band) :=
  decide (B.a < B.b) && check B 1 (minus A B) one w

theorem angle_bound (ha : A.Good 4 0 0)
    (hc : fullChain (angleTest A w) true 4 0 l = true) (hl : 4 ≤ q) (hu : q ≤ 8) :
    rate * edgeCost q * Real.exp (p₀*q) ≤ -A.P q := by
  obtain ⟨i,j,hk,hb⟩ := full_ok (by norm_num : (0:ℚ) ≤ 0) hc
    (show ((0:ℚ):ℝ) ≤ 8-q by norm_num; linarith) (by norm_num; linarith)
  simp only [angleTest,Bool.and_eq_true,decide_eq_true_eq] at hk
  let B : Band := ⟨true,i,j⟩
  obtain ⟨t,ht,he⟩ := Band.covers hb.lo hb.hi hk.1 true
  change B.dist t = 8-q at he
  have hx : B.x t = q := by rw [Band.x,he]; simp [axis,B]
  have hh : InBand 0 B.a B.b (B.dist t) := by rw [he]; exact hb
  have hs := check_ok (B := B) (minus_ok A B) one_ok (neg_cont A B) continuous_const hk.2 hh ht
    (by rw [hx]; exact hl) (by rw [hx]; exact hu)
    (show 0 ≤ -A.P (B.x t) by
      rw [hx]; simpa using ha.upper q (by simpa using hl))
  simpa only [Rat.cast_one,one_mul,hx] using hs

end Edge
end
end Leech24.Radial
