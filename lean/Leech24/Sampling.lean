import Leech24.IntegerTrace
import Leech24.AdjacentMeans
import Leech24.CycleGraph

/-!
# The three weight systems for each cycle, with exact integer denominators
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {y₀ : I → Space} {a : I → ℝ} {E : I → I → ℝ} {p h : I}

open Cycles
variable [NeZero n] {f : Fin n → ℝ} {e : Fin n}

inductive Sample
  | all
  | one
  | near
  deriving DecidableEq

def pulse {n : ℕ} [NeZero n] (j : Fin n) : ℤ := if j=0 then 1 else 0

def Sample.num (n : ℕ) [NeZero n] : Sample → Fin n → ℤ
  | .all => fun _ => 1
  | .one => pulse
  | .near => blendZ pulse

def Sample.den (n : ℕ) : Sample → ℤ
  | .all => n
  | .one => 1
  | .near => 52

def weight (n : ℕ) [NeZero n] (s : Sample) := scaled (s.num n) (s.den n)

def observe (s : Sample) (f : Fin n → ℝ) :=
  ∑ j, weight n s j * f j

theorem observe_mean (f : Fin n → ℝ) : observe .all f = mean f := by
  simp only [observe,weight,scaled,Sample.num,Sample.den,Int.cast_one,Int.cast_natCast,
    div_mul_eq_mul_div,one_mul,mean,sum_div]

theorem observe_one (f : Fin n → ℝ) : observe .one f = f 0 := by
  simp [observe,weight,scaled,Sample.num,Sample.den,pulse,ite_mul]

theorem observe_near (f : Fin n → ℝ) : observe .near f = blend f 0 := by
  have hh : weight n .near = blend (fun i : Fin n => (pulse i:ℝ)) := by
    funext j
    rw [weight,scaled,Sample.num,Sample.den,blend_cast]
    push_cast
    ring
  rw [observe,hh,← blend_adj]
  simp [pulse,ite_mul]

theorem weight_sum (n : ℕ) [NeZero n] (s : Sample) : ∑ i, weight n s i = 1 := by
  have he : ∑ i, weight n s i = observe s (fun _ : Fin n => 1) := by simp [observe]
  rw [he]
  cases s
  · rw [observe_mean,mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,div_self (len_pos n).ne']
  · rw [observe_one]
  rw [observe_near,blend]
  split <;> norm_num [nbr]

theorem shift_edge (p i j : Fin n) : Cycles.edge (p+i) (p+j) = Cycles.edge i j := by
  simp only [Cycles.edge,add_sub_assoc,add_assoc,add_right_inj]

theorem shift_near (p : Fin n) (f : Fin n → ℝ) :
    observe .near (fun j => f (p+j)) = blend f p := by
  rw [observe_near]
  simpa only [Cycles.turn,if_false,Bool.false_eq_true,Function.comp_def,add_zero] using
    (blend_turn f (p,false) 0)

end
end Leech24.Symmetry
