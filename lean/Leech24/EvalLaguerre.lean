import Leech24.IntegralLaguerre

/-!
# Computing a finite Laguerre combination by its integer recurrence
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
open Laguerre Intermediate
variable {P Q A B : ℤ[X]} {x y r : ℤ} {n m k : ℕ}

namespace Code
variable {a b c : Code} {f g u : ℝ → ℝ}

def step (t : Code) (n : ℕ) (p q : Code) : Code :=
  (((lit ((2*(n+1)+12)*unit)).sub ((lit (2*num)).mul t)).mul q).sub
    ((lit ((n+1)*(n+12)*unit^2)).mul p)

def scan (t : Code) (n : ℕ) (p q : Code) : List ℤ → Code
  | [] => lit 0
  | a::l => ((lit a).mul p).add (scan t (n+1) q (step t n p q) l)

def polynomial (t : Code) (l : List ℤ) : Code :=
  scan t 0 (lit 1) ((lit (12*unit)).sub ((lit (2*num)).mul t)) l

theorem Models.step (ha : Models r a f) (hp : Models r b (fun x => lift n (f x)))
    (hq : Models r c (fun x => lift (n+1) (f x))) :
    Models r (Code.step a n b c) (fun x => lift (n+2) (f x)) := by
  unfold Code.step
  apply Models.change ((((lit r _).minus ((lit r _).times ha)).times hq).minus
    ((lit r _).times hp))
  exact fun x => (lift_step n (f x)).symm

theorem Models.scan (ha : Models r a f) (hp : Models r b (fun x => lift n (f x)))
    (hq : Models r c (fun x => lift (n+1) (f x))) (l : List ℤ) :
    Models r (Code.scan a n b c l) (fun x => evalAt (blend n l) (f x)) := by
  induction l generalizing n b c with
  | nil => simpa only [Code.scan,evalAt,blend,eval_zero,Int.cast_zero] using Models.lit r 0
  | cons z l ih =>
    rw [Code.scan]
    apply Models.change (((lit r z).times hp).plus (ih hq (ha.step hp hq)))
    exact fun t => (blend_step n z l (f t)).symm

theorem Models.polynomial (ha : Models r a f) (l : List ℤ) :
    Models r (a.polynomial l) (fun x => evalAt (blend 0 l) (f x)) := by
  apply ha.scan
  · simpa [lift,family] using Models.lit r 1
  apply Models.change ((Models.lit r _).minus ((Models.lit r _).times ha))
  intro t
  simp only [lift,family,eval_sub,eval_mul,eval_X,eval_ofNat]
  push_cast
  rw [← pi_base]
  ring

end Code

end
end Leech24.Cert
