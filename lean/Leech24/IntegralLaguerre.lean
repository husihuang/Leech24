import Leech24.IntegerModel

/-!
# Clearing the factorials and the fixed rational scale
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
open Laguerre Intermediate

def unit : ℤ := 1000000000000000
def num : ℤ := 3141592653589793

theorem pi_base : (unit:ℝ) * p₀ = num := by norm_num [p₀,num,unit]

def blend (n : ℕ) : List ℤ → ℝ[X]
  | [] => 0
  | a::l => C ((a:ℝ)*(unit:ℝ)^n) * family n + blend (n+1) l

def twist (n : ℕ) : List ℤ → List ℤ
  | [] => []
  | a::l => ((-1:ℤ)^n*a)::twist (n+1) l

theorem blend_paired (n : ℕ) (l : List ℤ) : Paired (blend n l) (blend n (twist n l)) := by
  induction l generalizing n with
  | nil => exact paired_zero
  | cons a l ih =>
    rw [twist,blend,blend]
    refine Paired.add ?_ (ih (n+1))
    have ht := (paired_family n).mul ((a:ℝ)*(unit:ℝ)^n)
    rw [← mul_assoc,← map_mul] at ht
    push_cast
    convert ht using 1
    ring_nf

def lift (n : ℕ) (x : ℝ) := (unit:ℝ)^n * (family n).eval (p₀*x)
def evalAt (P : ℝ[X]) (x : ℝ) := P.eval (p₀*x)

theorem blend_step (n : ℕ) (a : ℤ) (l : List ℤ) (x : ℝ) :
    evalAt (blend n (a::l)) x =
      (a:ℝ)*lift n x + evalAt (blend (n+1) l) x := by
  rw [blend,evalAt,evalAt,eval_add,eval_mul,eval_C,lift,mul_assoc]

theorem lift_step (n : ℕ) (x : ℝ) :
    lift (n+2) x =
      ((((2*(n+1)+12)*unit:ℤ):ℝ) - ((2*num:ℤ):ℝ)*x) * lift (n+1) x -
      ((((n+1)*(n+12)*unit^2):ℤ):ℝ) * lift n x := by
  simp only [lift,family,eval_sub,eval_mul,eval_add,eval_X,eval_natCast,eval_one,eval_ofNat]
  push_cast
  rw [← pi_base]
  ring

end
end Leech24.Cert
