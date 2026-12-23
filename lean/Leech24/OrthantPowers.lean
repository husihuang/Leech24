import Leech24.OrthantGamma

/-!
# Mixed moments and the elementary shift in the exponent
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} {s : Finset ι} {m : ι → ℕ}

def squares (s : Finset ι) (x : ι → ℝ) := ∑ i ∈ s, x i ^ 2

def mixed (s : Finset ι) (k : ℕ) (m : ι → ℕ) (x : ι → ℝ) := squares s x ^ k * kernel m x

def mom (s : Finset ι) (k : ℕ) (m : ι → ℕ) := ∫ x, mixed s k m x

theorem mixed_next (s : Finset ι) (k : ℕ) (m : ι → ℕ) :
    mixed s (k+1) m = ∑ i ∈ s, mixed s k (raise m i 2) := by
  ext x
  simp only [mixed,Finset.sum_apply,kernel_raise,squares,← Finset.mul_sum,← Finset.sum_mul]
  rw [pow_succ,mul_assoc]

omit [DecidableEq ι] in
theorem mixed_zero (s : Finset ι) (m : ι → ℕ) : mixed s 0 m = kernel m := by
  ext; simp [mixed]

omit [DecidableEq ι] in
theorem mixed_int (s : Finset ι) (k : ℕ) (m : ι → ℕ) : Integrable (mixed s k m) := by
  classical
  induction k generalizing m with
  | zero => rw [mixed_zero]; exact kernel_int m
  | succ k ih =>
    rw [mixed_next]
    exact integrable_finset_sum' _ (fun i _ => ih (raise m i 2))

omit [DecidableEq ι] in
theorem mom_zero (s : Finset ι) (m : ι → ℕ) :
    mom s 0 m = ∏ i, ((m i).factorial:ℝ) := by rw [mom,mixed_zero,kernel_integral]

theorem mom_next (s : Finset ι) (k : ℕ) (m : ι → ℕ) :
    mom s (k+1) m = ∑ i ∈ s, mom s k (raise m i 2) := by
  unfold mom
  simp only [mixed_next,Finset.sum_apply]
  exact integral_finset_sum _ (fun i _ => mixed_int s k (raise m i 2))

theorem mom_unit (s : Finset ι) (m : ι → ℕ) (i : ι) :
    mom s 0 (raise m i 1) = ((m i:ℝ)+1)*mom s 0 m := by
  have he (j : ι) : ((raise m i 1 j).factorial:ℝ) =
      (if j = i then (m i:ℝ)+1 else 1)*((m j).factorial:ℝ) := by
    by_cases h : j = i
    · subst j; simp [raise,Nat.factorial_succ]
    simp [raise,h]
  simp only [mom_zero,he,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]

end
end Leech24.Dirichlet
