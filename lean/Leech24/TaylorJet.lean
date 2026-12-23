import Leech24.BallOperations
import Leech24.HornerCert

/-!
# Taylor coefficients from rounded integer products
-/
namespace Leech24.Enclose
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Complex (I)
open Cert
variable {x y n d e : ℤ} {z u v : ℂ} {t : ℝ}

variable {p : Z} {a b : Ball} {k m : ℕ}

structure Jet where
  re : List ℤ
  im : List ℤ
  err : ℤ

namespace Jet

def val (j : Jet) (t : ℝ) : ℂ :=
  ⟨Code.series t j.re,Code.series t j.im⟩

def step (a : Ball) (p : Z) (d : ℤ) (k : ℕ) :=
  a.advance p (d*(k+1:ℕ))

def build (p : Z) (d : ℤ) (a : Ball) (k : ℕ) : ℕ → Jet
  | 0 => ⟨[],[],0⟩
  | n+1 =>
    let j := build p d (step a p d k) (k+1) n
    ⟨a.center.x::j.re,a.center.y::j.im,a.err+j.err⟩

def term (v u : ℂ) (k : ℕ) := v*u^k / k.factorial

theorem step_ok (h : a.Has (term v u k)) (hu : u*d = p.val) (hd : 0 < d) :
    (step a p d k).Has (term v u (k+1)) := by
  apply h.advance _ (by positivity)
  rw [← hu,term,term,Nat.factorial_succ,pow_succ]
  push_cast
  have hn : ((k:ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  field_simp

theorem val_succ (n : ℕ) :
    (build p d a k (n+1)).val t =
    a.center.val + (t:ℂ)*(build p d (step a p d k) (k+1) n).val t := by
  rw [build]
  apply Complex.ext <;> simp [val,Code.series,Complex.mul_re,Complex.mul_im]

end Jet
end
end Leech24.Enclose
