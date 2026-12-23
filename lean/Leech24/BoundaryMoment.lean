import Leech24.ShiftMoment

/-!
# The one-coordinate boundary term in the moment recurrence
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} {s : Finset ι} {m : ι → ℕ}

theorem boundary (hi : i ∈ s) (k : ℕ) (hm : m i = 0) :
    mom s k m - mom (s.erase i) k m =
      2*(k:ℝ)*mom s (k-1) (raise m i 1) := by
  induction k generalizing m with
  | zero => simp [mom_zero]
  | succ k ih =>
    let b := raise m i 1
    have he (j : ι) (_hj : j ∈ s) :
        mom s k (raise m j 2) - (if j = i then 0 else mom (s.erase i) k (raise m j 2)) =
        2*(k:ℝ)*mom s (k-1) (raise b j 2) + (if j = i then 2*mom s k b else 0) := by
      by_cases h : j = i
      · subst j
        have ht := shifted hi k b
        have hb : b i = 1 := by simp [b,raise,hm]
        rw [show raise b i 1 = raise m i 2 from raise_add m i 1 1,hb] at ht
        simp only [if_true,sub_zero,ht,Nat.cast_one]
        ring
      rw [if_neg h,if_neg h,add_zero,ih (by simp [raise,Ne.symm h,hm])]
      rw [raise_comm m j i 2 1]
    have hh := Finset.sum_congr (show s = s from rfl) he
    rw [Finset.sum_sub_distrib,← mom_next,Finset.sum_add_distrib,unroll,Finset.sum_ite_eq',
      if_pos hi] at hh
    rw [← Finset.sum_erase_add _ (fun j => if j = i then 0 else mom (s.erase i) k (raise m j 2)) hi,
      if_pos rfl,add_zero,Finset.sum_congr rfl (fun j hj =>
        if_neg (Finset.mem_erase.mp hj).1),← mom_next] at hh
    rw [hh,Nat.cast_add_one,Nat.add_sub_cancel]
    unfold b
    ring

end
end Leech24.Dirichlet
