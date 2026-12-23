import Leech24.RoundBall

/-!
# Certified multiplication and repeated squaring
-/
namespace Leech24.Enclose
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Complex (I)
open Cert
variable {x y n d e : ℤ} {z u v : ℂ} {t : ℝ}

namespace Ball
variable {a b : Ball}

def square (a : Ball) := rounded (a.center.mul a.center) scale
  (a.err*(a.upper+a.center.size))

theorem Has.square (h : a.Has z) : a.square.Has (z*z) := by
  apply rounded_ok _ scale_pos
  rw [Z.val_mul,show (scale:ℂ)*(z*z)*scale - a.center.val*a.center.val =
      ((scale:ℂ)*z-a.center.val)*((scale:ℂ)*z+a.center.val) by ring,norm_mul,
      Int.cast_mul,Int.cast_add]
  exact mul_le_mul h ((norm_add_le _ _).trans (add_le_add h.abs a.center.bound))
    (norm_nonneg _) (Int.cast_nonneg.mpr h.nn)

def advance (a : Ball) (p : Z) (d : ℤ) :=
  rounded (a.center.mul p) d (a.err*p.size)

theorem Has.advance (h : a.Has z) (p : Z) (hd : 0 < d)
    (he : u*d = z*p.val) : (a.advance p d).Has u := by
  apply rounded_ok _ hd
  rw [mul_assoc,he,← mul_assoc,Z.val_mul,← sub_mul,norm_mul,Int.cast_mul]
  exact mul_le_mul h p.bound (norm_nonneg _) (Int.cast_nonneg.mpr h.nn)

def seed : Ball := ⟨⟨scale,0⟩,0⟩
theorem one : seed.Has 1 := by
  have he : seed.center.val = (scale:ℂ) := by apply Complex.ext <;> simp [seed]
  rw [Has,he]; simp [seed]

end Ball

end
end Leech24.Enclose
