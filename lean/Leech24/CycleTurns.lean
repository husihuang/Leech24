import Leech24.CycleDual

/-!
# Rotations and reflections of the cyclic index set
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

abbrev Turn (n : ℕ) := Fin n × Bool

def turns (n : ℕ) : List (Turn n) :=
  (List.finRange n).flatMap fun i => [(i,false),(i,true)]

def turn (v : Turn n) (i : Fin n) := if v.2 then v.1-i else v.1+i

theorem turn_bij (v : Turn n) : Function.Bijective (turn v) := by
  rcases v with ⟨a,_|_⟩
  · exact (Equiv.addLeft a).bijective
  exact (Equiv.subLeft a).bijective

def turnEquiv (v : Turn n) := Equiv.ofBijective (turn v) (turn_bij v)

theorem turn_sum (v : Turn n) (f : Fin n → ℝ) : ∑ i, f (turn v i) = ∑ i, f i :=
  Equiv.sum_comp (turnEquiv v) f

theorem turn_pair (v : Turn n) (k : Fin n) (i : Fin n) (f : Fin n → ℝ) :
    f (turn v (i-k)) + f (turn v (i+k)) = f (turn v i-k) + f (turn v i+k) := by
  unfold turn
  split
  · rw [show v.1-(i-k) = v.1-i+k by abel,show v.1-(i+k) = v.1-i-k by abel,add_comm]
  rw [add_sub_assoc,add_assoc]

theorem turn_lap (v : Turn n) (f : Fin n → ℝ) (i : Fin n) :
    lap (f ∘ turn v) i = lap f (turn v i) := by
  simp only [lap,Function.comp_apply]
  linarith only [turn_pair v 1 i f]

def undo (v : Turn n) : Turn n := if v.2 then v else (-v.1,false)

theorem turn_cancel (v : Turn n) (i : Fin n) : turn (undo v) (turn v i) = i := by
  rcases v with ⟨a,_|_⟩ <;> simp [turn,undo]

theorem turn_product (v : Turn n) (f g : Fin n → ℝ) :
    (∑ i, f (turn v i) * g i) = ∑ i, f i * g (turn (undo v) i) := by
  rw [← turn_sum v (fun i => f i * g (turn (undo v) i))]
  simp only [turn_cancel]

end
end Leech24.Cycles
