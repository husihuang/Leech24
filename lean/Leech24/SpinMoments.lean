import Leech24.SpinCharacters

/-!
# Second and fourth Krawtchouk moments for an arbitrary coordinate block
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def blockSum (s : Finset Ax) (c : Word) := ∑ i ∈ s, spin c i

theorem blockSum_insert {i : Ax} {s : Finset Ax} (hi : i ∉ s) (c : Word) :
    blockSum (insert i s) c = spin c i + blockSum s c := Finset.sum_insert hi

theorem blockK_one (s : Finset Ax) (c : Word) : blockK s 1 c = blockSum s c := by
  induction s using Finset.induction_on with
  | empty => rw [blockK_empty 0]; simp [blockSum]
  | @insert i s hi ih =>
    rw [blockK_insert hi 0,blockK_zero,ih,blockSum_insert hi]
    ring

theorem moment₂ (s : Finset Ax) (c : Word) :
    2 * blockK s 2 c = blockSum s c ^ 2 - s.card := by
  induction s using Finset.induction_on with
  | empty => rw [blockK_empty 1]; simp [blockSum]
  | @insert i s hi ih =>
    rw [blockK_insert hi 1,blockK_one,blockSum_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one]
    rcases spin_cases c i with h|h <;> rw [h] <;> linarith

theorem moment₃ (s : Finset Ax) (c : Word) :
    6 * blockK s 3 c = blockSum s c ^ 3 - (3*(s.card:ℝ)-2)*blockSum s c := by
  induction s using Finset.induction_on with
  | empty => rw [blockK_empty 2]; simp [blockSum]
  | @insert i s hi ih =>
    rw [blockK_insert hi 2,blockSum_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one]
    rcases spin_cases c i with h|h <;> rw [h] <;> linarith [moment₂ s c]

theorem moment₄ (s : Finset Ax) (c : Word) :
    24 * blockK s 4 c = blockSum s c ^ 4 - (6*(s.card:ℝ)-8)*blockSum s c^2 +
      3*s.card*(s.card-2:ℝ) := by
  induction s using Finset.induction_on with
  | empty => rw [blockK_empty 3]; simp [blockSum]
  | @insert i s hi ih =>
    rw [blockK_insert hi 3,blockSum_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one]
    rcases spin_cases c i with h|h <;> rw [h] <;> linarith [moment₃ s c]

theorem score₂ (c : Word) :
    2 * blockK Finset.univ 2 c = score c ^ 2 - 24 := by
  simpa [blockSum,spin_sum,Ax] using moment₂ Finset.univ c

theorem score₄ (c : Word) :
    24 * blockK Finset.univ 4 c = score c ^ 4 - 136*score c ^ 2 + 1584 := by
  have he := moment₄ Finset.univ c
  rw [blockSum,spin_sum,Finset.card_univ] at he
  norm_num [Ax] at he
  exact he

end
end Leech24.Frame
