import Leech24.BoundaryMoment

/-!
# A two-term recursion for all positive-orthant moments
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} {s : Finset ι} {m : ι → ℕ}

def nextLine (n : ℕ) (prev : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => prev (k+1) + 2*((k:ℚ)+1)*(n+2*k)/n * nextLine n prev k

def raw : ℕ → ℕ → ℚ
  | 0 => fun k => if k = 0 then 1 else 0
  | n+1 => nextLine (n+1) (raw n)

theorem raw_next (n k : ℕ) :
    (raw (n+1) (k+1):ℝ) = raw n (k+1) +
      2*((k:ℝ)+1)*(n+1+2*k)/(n+1)*raw (n+1) k := by
  rw [raw,nextLine]
  push_cast
  rfl

theorem raw_zero (n : ℕ) : raw n 0 = 1 := by cases n <;> simp [raw,nextLine]

omit [DecidableEq ι] in
theorem empty_mom (k : ℕ) : mom (∅ : Finset ι) k 0 = (raw 0 k:ℝ) := by
  cases k with
  | zero => simp [mom_zero,raw_zero]
  | succ k => simp [mom,mixed,squares,raw]

theorem recurrence (s : Finset ι) (k : ℕ) :
    (s.card:ℝ)*mom s (k+1) 0 - (∑ i ∈ s, mom (s.erase i) (k+1) 0) =
      2*((k:ℝ)+1)*(s.card+2*k)*mom s k 0 := by
  have hh := Finset.sum_congr (show s = s from rfl)
    (fun i hi => boundary hi (k+1) (m := 0) rfl)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,Nat.add_sub_cancel,
    sum_one,Nat.cast_add_one] at hh
  rw [hh,← mul_assoc]

omit [DecidableEq ι] in
theorem evaluation {n : ℕ} (h : s.card = n) (k : ℕ) : mom s k 0 = (raw n k:ℝ) := by
  classical
  induction n generalizing s k with
  | zero => rw [Finset.card_eq_zero.mp h,empty_mom]
  | succ n ih =>
    induction k with
    | zero => simp [mom_zero,raw_zero]
    | succ k hk =>
      have he (i : ι) (hi : i ∈ s) : mom (s.erase i) (k+1) 0 = (raw n (k+1):ℝ) :=
        ih (by rw [Finset.card_erase_of_mem hi,h,Nat.add_sub_cancel]) _
      have hh := recurrence s k
      rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,h,Nat.cast_add_one,hk] at hh
      rw [raw_next]
      apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
      rw [mul_add,← mul_assoc _ (_/_) _,mul_div_cancel₀ _ (by positivity)]
      linarith only [hh]

end
end Leech24.Dirichlet
