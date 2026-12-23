import Leech24.PairRanges

/-!
# Rounding a complex integer after division by a positive integer
-/
namespace Leech24.Enclose
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Complex (I)
open Cert
variable {x y n d e : ℤ} {z u v : ℂ} {t : ℝ}

def scale : ℤ := 10^60

theorem scale_pos : 0 < scale := by norm_num [scale]
theorem real_scale : 0 < (scale:ℝ) := Int.cast_pos.mpr scale_pos

structure Z where
  x : ℤ
  y : ℤ

namespace Z
def val (a : Z) : ℂ := ⟨a.x,a.y⟩
def size (a : Z) := |a.x| + |a.y|
def mul (a b : Z) : Z := ⟨a.x*b.x - a.y*b.y, a.x*b.y + a.y*b.x⟩
def quot (a : Z) (d : ℤ) : Z := ⟨a.x/d,a.y/d⟩

@[simp] theorem re (a : Z) : a.val.re = a.x := rfl
@[simp] theorem im (a : Z) : a.val.im = a.y := rfl
theorem size_nn (a : Z) : 0 ≤ a.size := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem bound (a : Z) : ‖a.val‖ ≤ (a.size:ℝ) := by
  simpa [size] using Complex.norm_le_abs_re_add_abs_im a.val

theorem val_mul (a b : Z) : (a.mul b).val = a.val*b.val := by
  apply Complex.ext <;> simp [mul,Complex.mul_re,Complex.mul_im]

theorem floor_lt (n : ℤ) (hd : 0 < d) : |(n:ℝ) - ((n/d:ℤ):ℝ)*d| ≤ d := by
  have h₁ := Int.ediv_mul_le n hd.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self n hd
  rw [add_mul,one_mul] at h₂
  rw [abs_le]
  constructor <;> exact_mod_cast (by omega)

theorem quot_bound (a : Z) (hd : 0 < d) :
    ‖a.val - (a.quot d).val * (d:ℂ)‖ ≤ 2 * (d:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,re,im,
    Complex.intCast_re,Complex.intCast_im,mul_zero,sub_zero,zero_add,quot,two_mul]
  exact add_le_add (floor_lt _ hd) (floor_lt _ hd)

end Z

end
end Leech24.Enclose
