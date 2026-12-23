import Leech24.EvalLaguerre

/-!
# Horner evaluation and positivity on a ray
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
variable {P Q A B : ℤ[X]} {x y r : ℤ} {n m k : ℕ}

namespace Code
variable {a b c : Code} {f g u : ℝ → ℝ}

def horner (a : Code) : List ℤ → Code
  | [] => lit 0
  | z::zs => (lit z).add (a.mul (horner a zs))

def series (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | z::zs => (z:ℝ)+x*series x zs

theorem Models.horner (ha : Models r a f) (l : List ℤ) :
    Models r (a.horner l) (fun x => series (f x) l) := by
  induction l with
  | nil => simpa only [Code.horner,series,Int.cast_zero] using Models.lit r 0
  | cons z zs ih => exact (Models.lit r z).plus (ha.times ih)

def nonneg (l : List ℤ) := l.all fun z => decide (0 ≤ z)

theorem nonneg_series {l : List ℤ} (h : nonneg l = true) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ series t l := by
  induction l with
  | nil => exact le_rfl
  | cons z zs ih =>
    change (decide (0 ≤ z) && nonneg zs) = true at h
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [series]
    exact add_nonneg (Int.cast_nonneg.mpr h.1) (mul_nonneg ht (ih h.2))

theorem Models.at_int (ha : Models r a f) : f (r:ℝ) = a.value := by
  obtain ⟨P,hp,he⟩ := ha
  rw [← he]
  change P.eval₂ (Int.castRingHom ℝ) ((Int.castRingHom ℝ) r) =
    (Int.castRingHom ℝ) a.value
  rw [eval₂_at_apply,hp.at_radix]

theorem Laguerre_at_zero (l : List ℤ) :
    (blend 0 l).eval 0 = (((var 0).polynomial l).value:ℝ) := by
  simpa only [evalAt,Int.cast_zero,mul_zero] using ((Models.var 0).polynomial l).at_int

end Code

end
end Leech24.Cert
