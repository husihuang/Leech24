import Leech24.ShellResidue

/-!
# Reading a histogram from a carry-free integer sum
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Finset

variable {ι : Type*} {B : ℕ}

theorem smaller_mass (s : Finset ι) (f : ι → ℕ) (d : ℕ) (hs : s.card < B) :
    (∑ i ∈ s, if f i < d then B^(f i) else 0) < B^d := by
  have hp : 0 < B := Nat.zero_le _ |>.trans_lt hs
  cases d with
  | zero => simp
  | succ d =>
    have hh (i) : (if f i < d+1 then B^(f i) else 0) ≤ B^d := by
      split
      · apply Nat.pow_le_pow_right hp; omega
      exact Nat.zero_le _
    refine lt_of_le_of_lt (sum_le_sum fun i _ => hh i) ?_
    rw [sum_const,smul_eq_mul,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hs (pow_pos hp _)

theorem carry_free (s : Finset ι) (f : ι → ℕ) (d : ℕ) (hs : s.card < B) :
    (∑ i ∈ s, B^(f i)) / B^d % B = (s.filter fun i => f i = d).card := by
  let low := ∑ i ∈ s, if f i < d then B^(f i) else 0
  let high := ∑ i ∈ s, if d < f i then B^(f i - (d+1)) else 0
  let mid := (s.filter fun i => f i = d).card
  have hp : 0 < B := Nat.zero_le _ |>.trans_lt hs
  have hl : low < B^d := smaller_mass s f d hs
  have hm : mid < B := (card_filter_le _ _).trans_lt hs
  have he : (∑ i ∈ s, B^(f i)) = low + (mid + high*B)*B^d := by
    unfold low mid high
    rw [show (s.filter fun i => f i = d).card =
      ∑ i ∈ s, if f i = d then 1 else 0 by simp]
    rw [sum_mul,← sum_add_distrib,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (f i) d with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h]
    rw [if_neg h.not_gt,if_neg h.ne',if_pos h,zero_add,zero_add,mul_assoc,← pow_succ',
      ← pow_add,Nat.sub_add_cancel h]
  rw [he,Nat.add_mul_div_right _ _ (pow_pos hp _),Nat.div_eq_of_lt hl,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hm]

end
end Leech24.Counting
