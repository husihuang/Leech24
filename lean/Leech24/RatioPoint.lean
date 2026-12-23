import Leech24.RatioTests

/-!
# A uniform estimate for the quotient V over U
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Angle Radial Radial.Edge Cert
variable {x : ℝ} {l h : ℚ} {A B : Coefs}

theorem vl (hx : 0 ≤ x) (hl : x ≤ 1/12) :
    VL.atQ (coord x) = Bernstein.scale x * edgeV x := by
  rw [vl_eval,show coord x/4-1=x by unfold coord; ring,Bernstein.scale_V hx,edgeL,
    max_eq_left (by linarith)]
  norm_num

theorem vr (hx : 1/12 ≤ x) :
    VR.atQ (coord x) = Bernstein.scale x * edgeV x := by
  rw [vr_eval,show coord x/4-1=x by unfold coord; ring,Bernstein.scale_V (by linarith),
    edgeL,max_eq_right (by linarith)]

theorem Uq (x : ℝ) : U.atQ (coord x) = edgeU x := by
  rw [u_eval,show coord x/4-1=x by unfold coord; ring]

theorem Zq (x : ℝ) : Z.atQ (coord x) = Bernstein.scale x := by
  rw [z_eval,show coord x/4-1=x by unfold coord; ring]

theorem use_G (hn : l < h) (ht : interval l h (gForm A B) = true)
    (hl : l ≤ x) (hu : x ≤ h)
    (ha : A.atQ (coord x) = Bernstein.scale x * edgeV x)
    (hb : B.atQ (coord (x/fac)) = Bernstein.scale (x/fac) * edgeV (x/fac))
    (hp : 0 ≤ x) :
    edgeV (x/fac) * edgeU x ≤ 1.000066 * edgeV x * edgeU (x/fac) := by
  have hh := interval_ok hn (gOK A B) (by unfold G coord; fun_prop) ht hl hu
  rw [G,ha,hb,Uq,Uq,Zq,Zq] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (Bernstein.scale_pos hp)
    (Bernstein.scale_pos (div_nonneg hp fac_pos.le)))
  linarith only [hh]

theorem compare (hp : 0 ≤ x) (hx : x ≤ 0.84) :
    edgeV (x/fac) * edgeU x ≤ 1.000066 * edgeV x * edgeU (x/fac) := by
  have hf := div_nonneg hp fac_pos.le
  have hle : x/fac ≤ x := div_le_self hp fac_ge
  rcases le_total x (1/12) with hl|hl
  · refine use_G (by norm_num) left_test (by simpa using hp) (by simpa using hl)
      (vl hp hl) (vl hf (hle.trans hl)) hp
  rcases le_total (x/fac) (1/12) with hr|hr
  · have h := (div_le_iff₀ fac_pos).mp hr
    unfold fac at h
    exact use_G (by norm_num) mid_test (by simpa using hl) (by norm_num; linarith)
      (vr hl) (vl hf hr) hp
  have h := (le_div_iff₀ fac_pos).mp hr
  unfold fac at h
  exact use_G (by norm_num) right_test (by norm_num; linarith) (by norm_num; linarith)
    (vr hl) (vr hr) hp

theorem small_tail (hl : 0.839 ≤ x) (hu : x ≤ 1) : edgeV x ≤ 0.184 * edgeU x := by
  have hh := interval_ok (by norm_num) hOK (by unfold H coord; fun_prop)
    tail_test (by norm_num; linarith : ((839/1000:ℚ):ℝ) ≤ x) (by simpa)
  rw [H,vr (by linarith),Uq,Zq] at hh
  apply le_of_mul_le_mul_left _ (Bernstein.scale_pos (by linarith : 0 ≤ x))
  linarith only [hh]

end
end Leech24.Lifted
