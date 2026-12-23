import Leech24.EdgeCode

/-!
# Agreement with the geometric edge factor at both sides of the break
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Edge

open Cert Angle
variable {q t : ℝ} {B : Band} {s : Bool}

def piece (B : Band) := if B.b ≤ 11/3 then VR else VL

def splitOK (B : Band) := B.s && clean B.a B.b (11/3)

theorem v_eval (h : splitOK B = true) {d : ℝ} {g : ℚ}
    (hd : InBand g B.a B.b d) (hl : 4 ≤ 8-d) :
    (piece B).atQ (8-d) = Z.atQ (8-d)*edgeV ((8-d)/4-1) := by
  rw [z_eval,Bernstein.scale_V (by linarith)]
  simp only [splitOK,clean,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rw [piece,edgeL]
  by_cases he : B.b ≤ 11/3
  · have hh : (B.b:ℝ) ≤ 11/3 := by simpa using (Rat.cast_le (K := ℝ)).mpr he
    rw [if_pos he,vr_eval,max_eq_right (by linarith [hd.hi] : 0 ≤ (8-d)/4-1-1/12)]
  have hh : 11/3 ≤ (B.a:ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr (h.2.resolve_left he)
  rw [if_neg he,vl_eval,max_eq_left (by linarith [hd.lo] : (8-d)/4-1-1/12 ≤ 0)]
  simp

theorem cost_square (hl : 4 ≤ q) (hu : q ≤ 8) :
    edgeCost q ^ 2 = q/2 * (edgeV (q/4-1)^25 / edgeU (q/4-1)^23) := by
  have hx : 0 ≤ q/4-1 := by linarith
  obtain ⟨_,hv,_⟩ := Bernstein.signs_H3 hx (by linarith)
  have hu' := edgeU_pos hx
  have hv' : 0 < edgeV (q/4-1) := by linarith
  rw [edgeCost,if_pos ⟨hl,hu⟩,mul_pow,Real.sq_sqrt (by linarith),div_pow,
    ← Real.rpow_mul_natCast hv'.le,← Real.rpow_mul_natCast hu'.le]
  norm_num [p]

end Edge
end
end Leech24.Radial
