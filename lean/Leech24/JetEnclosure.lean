import Leech24.TaylorRemainder

/-!
# From truncated sums to complex exponential enclosures
-/
namespace Leech24.Enclose
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Complex (I)
open Cert
variable {x y n d e : ℤ} {z u v : ℂ} {t : ℝ}

variable {p : Z} {a b : Ball} {k m : ℕ}

namespace Jet

def approx (p : Z) (d : ℤ) (a : Ball) (n : ℤ) : Jet :=
  let j := build p d a 0 49
  ⟨j.re,j.im,j.err+tail a n⟩

theorem approx_ok (h : a.Has v) (hu : u*d = p.val) (hd : 0 < d)
    (hb : ‖u‖ ≤ (n:ℝ)) (hn : n ≤ 4) (ht : ‖(t:ℂ)‖ ≤ 1) :
    ‖(scale:ℂ)*(v*Complex.exp (u*t)) - (approx p d a n).val t‖ ≤ ((approx p d a n).err:ℝ) := by
  have h0 : a.Has (term v u 0) := by simpa [term] using h
  change ‖_ - (build p d a 0 49).val t‖ ≤ (((build p d a 0 49).err + tail a n:ℤ):ℝ)
  rw [Int.cast_add,add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (tail_ok h hb hn ht)
    (uniform h0 hu hd ht 49))

def point (j : Jet) : Ball := ⟨⟨j.re.sum,j.im.sum⟩,j.err⟩

theorem point_val (j : Jet) : j.point.center.val = j.val 1 := by
  have hs (l : List ℤ) : Code.series 1 l = (l.sum:ℝ) := by
    induction l <;> simp_all [Code.series]
  apply Complex.ext <;> simp [val,point,hs]

theorem point_ok (hu : u*d = p.val) (hd : 0 < d) (hb : ‖u‖ ≤ 1) :
    (approx p d Ball.seed 1).point.Has (Complex.exp u) := by
  rw [Ball.Has,point_val]
  have h := approx_ok (n := 1) Ball.one hu hd (by simpa using hb) (by decide)
    (t := 1) (by simp)
  simpa only [Complex.ofReal_one,one_mul,mul_one] using h

end Jet

end
end Leech24.Enclose
