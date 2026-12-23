import Leech24.ComplexInteger

/-!
# Error propagation for fixed-point complex arithmetic
-/
namespace Leech24.Enclose
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Complex (I)
open Cert
variable {x y n d e : ℤ} {z u v : ℂ} {t : ℝ}

structure Ball where
  center : Z
  err : ℤ

namespace Ball
variable {a b : Ball}

def Has (a : Ball) (z : ℂ) := ‖(scale:ℂ)*z - a.center.val‖ ≤ (a.err:ℝ)
def upper (a : Ball) := a.center.size + a.err
def rounded (a : Z) (d e : ℤ) : Ball := ⟨a.quot d,e/d+3⟩

theorem Has.nn (h : a.Has z) : 0 ≤ a.err := Int.cast_nonneg.mp ((norm_nonneg _).trans (show ‖(scale:ℂ)*z-a.center.val‖ ≤ (a.err:ℝ) from h))

theorem Has.abs (h : a.Has z) : ‖(scale:ℂ)*z‖ ≤ (a.upper:ℝ) := by
  rw [upper,Int.cast_add,add_comm]
  exact (norm_le_norm_sub_add _ a.center.val).trans (add_le_add h a.center.bound)

theorem rounded_ok (p : Z) (hd : 0 < d)
    (h : ‖(scale:ℂ)*z*d - p.val‖ ≤ (e:ℝ)) : (rounded p d e).Has z := by
  have hd' : 0 < (d:ℝ) := Int.cast_pos.mpr hd
  have he : (e:ℝ) < (((e/d:ℤ):ℝ)+1)*d := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self e hd
  change ‖(scale:ℂ)*z - (p.quot d).val‖ ≤ ((e/d+3:ℤ):ℝ)
  rw [Int.cast_add,Int.cast_ofNat]
  apply le_of_mul_le_mul_right _ hd'
  conv_lhs => rhs; rw [← abs_of_pos hd',← Complex.norm_intCast]
  rw [← norm_mul,sub_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ p.val _).trans
  linarith only [h,p.quot_bound hd,he]

end Ball

end
end Leech24.Enclose
