import Leech24.ExponentialPoint

/-!
# Addition, multiplication and enlargement of complex error disks
-/
namespace Leech24.Enclose.Ball
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


variable {a b : Ball} {u v : ℂ} {d : ℤ}

def zero : Ball := ⟨⟨0,0⟩,0⟩
def add (a b : Ball) : Ball :=
  ⟨⟨a.center.x+b.center.x,a.center.y+b.center.y⟩,a.err+b.err⟩
def mul (a b : Ball) : Ball := rounded (a.center.mul b.center) scale
  (a.err*b.upper + a.center.size*b.err)
def enlarge (a : Ball) (d : ℤ) : Ball := ⟨a.center,a.err+d⟩

theorem zero_ok : zero.Has 0 := by
  have h : zero.center.val = 0 := by apply Complex.ext <;> simp [zero]
  rw [Has,h]
  simp [zero]

theorem Has.add (ha : a.Has u) (hb : b.Has v) : (a.add b).Has (u+v) := by
  have he : (a.add b).center.val = a.center.val+b.center.val := by
    apply Complex.ext <;> simp [Ball.add]
  rw [Has,he,mul_add,add_sub_add_comm]
  apply (norm_add_le _ _).trans
  simpa only [Ball.add,Int.cast_add] using add_le_add ha hb

theorem Has.mul (ha : a.Has u) (hb : b.Has v) : (a.mul b).Has (u*v) := by
  apply rounded_ok _ scale_pos
  rw [Z.val_mul,show (scale:ℂ)*(u*v)*scale - a.center.val*b.center.val =
    ((scale:ℂ)*u-a.center.val)*((scale:ℂ)*v)+a.center.val*((scale:ℂ)*v-b.center.val) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul a.center.val,Int.cast_add,Int.cast_mul,Int.cast_mul]
  exact add_le_add (mul_le_mul ha hb.abs (norm_nonneg _) (Int.cast_nonneg.mpr ha.nn))
    (mul_le_mul a.center.bound hb (norm_nonneg _) (Int.cast_nonneg.mpr a.center.size_nn))

theorem Has.enlarge (ha : a.Has u) (hd : (scale:ℝ)*‖v-u‖ ≤ (d:ℝ)) :
    (a.enlarge d).Has v := by
  change ‖(scale:ℂ)*v-a.center.val‖ ≤ ((a.err+d:ℤ):ℝ)
  rw [Int.cast_add,add_comm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((scale:ℂ)*u) _).trans
  rw [← mul_sub,norm_mul,Complex.norm_intCast,abs_of_pos real_scale]
  exact add_le_add hd ha

theorem Has.project (ha : a.Has u) :
    (a.center.x:ℝ) - a.err ≤ (scale:ℝ)*u.re ∧ (scale:ℝ)*u.re ≤ (a.center.x:ℝ) + a.err := by
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans
    (show ‖(scale:ℂ)*u-a.center.val‖ ≤ (a.err:ℝ) from ha))
  simp only [Complex.sub_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    zero_mul,sub_zero,Z.re] at h
  constructor <;> linarith only [h.1,h.2]

end
end Leech24.Enclose.Ball
