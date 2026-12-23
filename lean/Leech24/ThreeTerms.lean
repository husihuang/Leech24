import Leech24.TernaryLifts

/-!
# The exact cardinality at each degree of the three-term product
-/
namespace Leech24.Ternary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Counting
variable {p s d : ℕ} {h k : ℤ} {a b r z : ZVec} {N : Submodule ℤ Space} {c : code N}

def valid (p : ℕ) (b : ZVec) (h : ℤ) (d : ℕ) (u : Choice) : Prop :=
  2 ∣ tot (translate p (base b) u) - tag b h ∧ Counting.cost p (base b) u = d

def liftPoint (p : ℕ) (b : ZVec) (u : Choice) := shiftNum p b (translate p (base b) u)

theorem degree_iff (hp : family p) (u : Choice)
    (hd : floorSq p (base b) + 8*p*d = 4*s) :
    Frame.energy (liftPoint p b u) = s ↔ Counting.cost p (base b) u = d := by
  have he := shift_value p b (translate p (base b) u)
  rw [value_eq (pos hp)] at he
  change _ = 4 * (Frame.energy (liftPoint p b u):ℤ) at he
  have hf : floorSq p (base b) + 8*p*Counting.cost p (base b) u =
      4*Frame.energy (liftPoint p b u) := by exact_mod_cast he
  constructor
  · intro hh
    rw [hh,← hd] at hf
    exact Nat.eq_of_mul_eq_mul_left (by have := pos hp; omega) (Nat.add_left_cancel hf)
  intro hi
  rw [hi,hd] at hf
  omega

theorem lifting (hp : family p) (hs : s ≤ cutoff p) (hb : 2 ∣ tot b)
    (hd : floorSq p (base b) + 8*p*d = 4*s) (h : ℤ) :
    Set.BijOn (liftPoint p b) {u | valid p b h d u} (lifts p b h s) := by
  have hi : Function.Injective (liftPoint p b) :=
    (shift_inj hp b).comp (shift_unique p (base b))
  refine ⟨?_,hi.injOn,?_⟩
  · intro u hu
    exact ⟨(shift_rep _ _ _).mpr ⟨_,rfl⟩,(shift_congruence hp hb h _).mpr hu.1,
      (degree_iff hp u hd).mpr hu.2⟩
  rintro a ⟨ha,hq,he⟩
  obtain ⟨z,rfl⟩ := (shift_rep p b a).mp ha
  obtain ⟨u,rfl⟩ := complete hp hs he
  exact ⟨u,⟨(shift_congruence hp hb h _).mp hq,(degree_iff hp u hd).mp he⟩,rfl⟩

end
end Leech24.Ternary
