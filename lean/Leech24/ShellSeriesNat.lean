import Leech24.SeriesWeights

/-!
# A single nonnegative integer carrying all required shell counts
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

def bucket (n K : ℕ) (b : ℤ) (R : ZVec) : ℕ :=
  if retain n K R then
    exponent (start n R) * parityCount n (index n K - start n R) b R
  else 0

def series (n K : ℕ) (C : ZVec) := ∑ l : Label, bucket n K (flag l) (vector n C l)

theorem bucket_eq (n K : ℕ) (C : ZVec) (l : Label) :
    bucket n K (flag l) (vector n C l) =
      ∑ p : Choice, if included n K C (l,p) then radix ^ degree n C (l,p) else 0 := by
  by_cases h : retain n K (vector n C l)
  · rw [bucket,if_pos h,exp_eq,parity_eval,mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [included,h,true_and,shifts,degree,pow_add,parityWeight,mul_ite,mul_zero]
  simp only [bucket,included,h,if_false,false_and,sum_const_zero]

theorem series_eq (n K : ℕ) (C : ZVec) :
    series n K C = ∑ u : Input, if included n K C u then radix ^ degree n C u else 0 := by
  unfold series
  conv => rhs; rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun l _ => bucket_eq n K C l

theorem family_size : Fintype.card Input < radix := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun]
  simp only [Ax,Fintype.card_fin,radix]
  decide

end
end Leech24.Counting
