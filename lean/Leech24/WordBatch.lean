import Leech24.ShellSeriesNat

/-!
# Binary codeword summation in disjoint intervals
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

def term (n K : ℕ) (C : ZVec) (b : ℤ) (t : ℕ) :=
  bucket n K b (raw n C b (decoded (generate t 12)))

def atWord (n K : ℕ) (C : ZVec) (t : ℕ) :=
  term n K C 0 t + term n K C 1 t

def batch (n K : ℕ) (C : ZVec) (a len : ℕ) :=
  ∑ t ∈ range len, atWord n K C (a+t)

theorem evaluation (n K : ℕ) (C : ZVec) :
    series n K C = batch n K C 0 4096 := by
  rw [series,Fintype.sum_prod_type,sum_comm,batch]
  simp only [zero_add,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro t _
  rw [Fin.sum_univ_two,atWord,term,term,packed_word]
  rfl

theorem batch_add (n K : ℕ) (C : ZVec) (a i j : ℕ) :
    batch n K C a (i+j) = batch n K C a i + batch n K C (a+i) j := by
  simp only [batch,sum_range_add,add_assoc]

end
end Leech24.Counting
