import Leech24.OrthantPowers

/-!
# Recurrences for the moments of a sum of squares
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} {s : Finset ι} {m : ι → ℕ}

theorem unroll (s : Finset ι) (k : ℕ) (m : ι → ℕ) :
    (∑ j ∈ s, 2*(k:ℝ)*mom s (k-1) (raise m j 2)) = 2*(k:ℝ)*mom s k m := by
  cases k with
  | zero => simp
  | succ k => rw [← Finset.mul_sum,Nat.add_sub_cancel,← mom_next]

theorem shifted (hi : i ∈ s) (k : ℕ) (m : ι → ℕ) :
    mom s k (raise m i 1) = ((m i:ℝ)+1)*mom s k m +
      2*(k:ℝ)*mom s (k-1) (raise m i 2) := by
  induction k generalizing m with
  | zero => simp [mom_unit]
  | succ k ih =>
    have he (j : ι) : mom s k (raise (raise m i 1) j 2) =
        (((m i:ℝ)+1)*mom s k (raise m j 2) +
        (if i = j then 2*mom s k (raise m j 2) else 0)) +
        2*(k:ℝ)*mom s (k-1) (raise (raise m i 2) j 2) := by
      rw [raise_comm m i j 1 2,ih,raise_comm m j i 2 2]
      by_cases h : i = j
      · subst j; simp [raise]; ring
      simp [raise,h]
    rw [mom_next,Finset.sum_congr rfl (fun j _ => he j),
      Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      ← mom_next,Finset.sum_ite_eq,if_pos hi,unroll,Nat.add_sub_cancel,Nat.cast_add_one]
    ring

theorem sum_one (s : Finset ι) (k : ℕ) :
    (∑ i ∈ s, mom s k (raise 0 i 1)) = ((s.card:ℝ)+2*k)*mom s k 0 := by
  rw [Finset.sum_congr rfl (fun i hi => shifted hi k 0),Finset.sum_add_distrib,unroll]
  simp only [Pi.zero_apply,Nat.cast_zero,zero_add,one_mul,
    Finset.sum_const,nsmul_eq_mul,add_mul]

end
end Leech24.Dirichlet
