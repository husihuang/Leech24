import Leech24.QuadraticFloor

/-!
# Checking the quartic lower bounds by completing a square
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Finset
variable {x a b c : ℝ} {s : Bool}

structure Quart where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def Quart.value (F : Quart) (x : ℝ) :=
  (F.a:ℝ) + F.b*x + F.c*x^2 + F.d*x^3 + F.e*x^4

def star (x : ℝ) := (x-2)/4

def Quart.atSite (F : Quart) (x : ℝ) := 156 * F.value (star x)

structure FloorCert where
  low : ℤ
  pivot : ℤ
  slope : ℤ

def Quart.shift (F : Quart) (w : FloorCert) : Quart :=
  ⟨156*F.a + 2*w.slope - w.low,156*F.b + 4*w.slope,156*F.c,156*F.d,156*F.e⟩

def Quart.Check (P : Quart) (h : ℤ) (s : Bool) :=
  0 < P.e ∧ test₂ (4*P.e*(P.c-h)-P.d*P.d) (4*P.e*P.b-2*P.d*h)
    (4*P.e*P.a-h*h) s

instance (P : Quart) (h : ℤ) (s : Bool) : Decidable (P.Check h s) := by
  unfold Quart.Check; infer_instance

theorem Quart.Check.sound {P : Quart} {h : ℤ} (hh : P.Check h s)
    (hl : -33/20 ≤ x) (hu : s = true → x ≤ -1/2) : 0 ≤ P.value x := by
  have he := hh.2.sound hl hu
  push_cast at he
  have hp : (0:ℝ) < P.e := by exact_mod_cast hh.1
  apply nonneg_of_mul_nonneg_right _ hp
  unfold Quart.value
  linarith only [he,sq_nonneg (2*(P.e:ℝ)*x^2+P.d*x+h)]

def Test (P : Quart) (w : FloorCert) (s : Bool) := (P.shift w).Check w.pivot s
instance (P : Quart) (w : FloorCert) (s : Bool) : Decidable (Test P w s) := by
  unfold Test; infer_instance

theorem Test.sound {P : Quart} {w : FloorCert} (ht : Test P w s)
    (hl : -4.6 ≤ x) (hu : s = true → x ≤ 0) :
    (w.low:ℝ) ≤ P.atSite x + w.slope*x := by
  have he := Quart.Check.sound ht (x := star x) (by unfold star; linarith)
    (fun hh => by unfold star; linarith [hu hh])
  rw [← sub_nonneg,Quart.atSite]
  refine he.trans_eq ?_
  unfold Quart.value Quart.shift star
  push_cast
  ring

end
end Leech24.Cycles
