import Leech24.ComparisonBlocks

/-!
# A nonredundant parametrization of the inputs for Table B4
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

def four (w a b : ℕ) : Four := ⟨a,b,24-w-a,w-b⟩
def six (w a c b d : ℕ) : Six := ⟨a,b,c,d,w-a-c,24-w-b-d⟩
def wordWeights : Finset ℕ := insert 0 ((range 9).image (fun i => 8+i*2))

theorem word_weight {w : ℕ} :
    w ∈ wordWeights ↔ w = 0 ∨ (8 ≤ w ∧ w ≤ 24 ∧ 2 ∣ w) := by
  simp only [wordWeights,mem_insert,mem_image,mem_range]
  constructor
  · rintro (rfl|⟨i,hi,rfl⟩) <;> omega
  rintro (rfl|⟨h₁,h₂,h₃⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨(w-8)/2,by omega,by omega⟩

theorem weight_le {w : ℕ} (hw : w ∈ wordWeights) : w ≤ 24 := by
  rw [word_weight] at hw;omega

theorem four_iff (x : Four) (w a b : ℕ) (hw : w ≤ 24) :
    a ≤ 24-w ∧ b ≤ w ∧ four w a b = x ↔
    x.total = 24 ∧ x.odd = w ∧ x.a = a ∧ x.b = b := by
  cases x
  simp only [four,Four.mk.injEq,Four.total,Four.odd]
  omega

theorem six_iff (x : Six) (w a c b d : ℕ) (hw : w ≤ 24) :
    a ≤ w ∧ c ≤ w-a ∧ b ≤ 24-w ∧ d ≤ 24-w-b ∧ six w a c b d = x ↔
    x.total = 24 ∧ x.odd = w ∧ x.a = a ∧ x.c = c ∧ x.b = b ∧ x.d = d := by
  cases x
  simp only [six,Six.mk.injEq,Six.total,Six.odd]
  omega

theorem four_weight {w a b : ℕ} (hb : b ≤ w) : (four w a b).odd = w :=
  by unfold four Four.odd;dsimp;omega

theorem six_weight {w a b c d : ℕ} (ha : a ≤ w) (hc : c ≤ w-a) :
    (six w a c b d).odd = w := by unfold six Six.odd;dsimp;omega

theorem accumulate_sum (f : ℕ → ℕ) (n : ℕ) : accumulate f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate,sum_range_succ,ih]

theorem upto_sum (m : ℕ) (f : ℕ → ℕ) : upto m f = ∑ i ∈ range (m+1), f i :=
  accumulate_sum _ _

theorem weights_sum (f : ℕ → ℕ) : weights f = ∑ w ∈ wordWeights, f w := by
  have hn : 0 ∉ (range 9).image (fun i => 8+i*2) := by simp
  have hi : Set.InjOn (fun i => 8+i*2) (↑(range 9) : Set ℕ) := by
    intro i _ j _ h
    change 8+i*2 = 8+j*2 at h
    omega
  rw [weights,wordWeights,sum_insert hn,sum_image hi,upto_sum]

end
end Leech24.Comparison
