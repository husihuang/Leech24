import Leech24.PhaseScalar
import Leech24.PhaseBalls

/-!
# Bounding the effect of substituting a rational value for pi
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

open Enclose

def pNum : ℤ := 314159265358979323846
def pDen : ℤ := 10^20
def pRat : ℝ := (pNum:ℝ)/pDen

theorem pBounds : 3 ≤ pRat ∧ pRat ≤ 4 ∧ |pi-pRat| ≤ 1/10^20 := by
  have h := Real.pi_gt_d20
  have h' := Real.pi_lt_d20
  unfold pRat pNum pDen
  rw [abs_le]
  push_cast
  constructor
  · norm_num
  constructor
  · norm_num
  constructor <;> linarith only [h,h']

def target (p : ℝ) (u : Enclose.Z) := (p:ℂ)*u.val/4608

theorem target_norm (p : ℝ) (u : Enclose.Z) (h : u.size ≤ 128*4608) :
    ‖target p u‖ ≤ |p| * 128 := by
  have hb : ‖u.val‖ ≤ 128*4608 := u.bound.trans (by exact_mod_cast h)
  rw [target,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg p)]

theorem target_diff {u : Enclose.Z} (h : u.size ≤ 128*4608) :
    ‖target pi u-target pRat u‖ ≤ 128/10^20 := by
  rw [show target pi u-target pRat u = target (pi-pRat) u by
    unfold target;push_cast;ring]
  exact (target_norm _ _ h).trans (by linarith only [pBounds.2.2])

theorem scaled_exp (u : Enclose.Z) (hu : u.x ≤ 0) (h : u.size ≤ 128*4608) :
    (Enclose.scale:ℝ) * ‖Complex.exp (target pi u) - Complex.exp (target pRat u)‖ ≤
      (((10:ℤ)^45):ℝ) := by
  have he : ‖Complex.exp (target pRat u)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp [target,Complex.mul_re]
    have hp : 0 ≤ pRat := by linarith [pBounds.1]
    have hx : (u.x:ℝ) ≤ 0 := by exact_mod_cast hu
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp hx) (by norm_num)
  have hd := target_diff h
  have hh := Complex.norm_exp_sub_one_le (hd.trans (by norm_num))
  have hn : ‖Complex.exp (target pi u) - Complex.exp (target pRat u)‖ ≤
      2*(128/10^20) := by
    rw [show Complex.exp (target pi u) - Complex.exp (target pRat u) =
      Complex.exp (target pRat u)*(Complex.exp (target pi u-target pRat u)-1) by
        rw [mul_sub,← Complex.exp_add,show target pRat u+(target pi u-target pRat u) = target pi u by ring,mul_one],norm_mul]
    simpa only [one_mul] using mul_le_mul he
      (hh.trans (mul_le_mul_of_nonneg_left hd (by norm_num))) (norm_nonneg _) zero_le_one
  exact (mul_le_mul_of_nonneg_left hn real_scale.le).trans (by norm_num [Enclose.scale])

end
end Leech24.PhaseTest
