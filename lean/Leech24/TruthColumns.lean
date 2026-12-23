import Leech24.Geometry

/-!
# Truth tables for simultaneous support conditions
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


def full (n : ℕ) : ℕ := (2:ℕ)^(2^n)-1

def col : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1,k =>
      if k=n then full n <<< (2^n)
      else ((col n k &&& full n) ||| (col n k <<< (2^n)))

theorem full_ok (n j : ℕ) : (full n).testBit j = decide (j < 2^n) := by
  rw [full,Nat.testBit_two_pow_sub_one]

theorem col_low {n j : ℕ} (hj : j < 2^n) (k : ℕ) :
    (col (n+1) k).testBit j = if k=n then false else (col n k).testBit j := by
  rw [col]
  split <;> simp [full_ok,hj,not_le.mpr hj]

theorem col_high (n j k : ℕ) (hj : j < 2^n) :
    (col (n+1) k).testBit (2^n+j) = if k=n then true else (col n k).testBit j := by
  rw [col]
  split <;> simp [full_ok,hj]

theorem row_exists (n : ℕ) (f : ℕ → Prop) :
    ∃ j < 2^n, ∀ k < n, ((col n k).testBit j = true ↔ f k) := by
  induction n with
  | zero => exact ⟨0,by norm_num,by simp⟩
  | succ n ih =>
    obtain ⟨j,hj,h⟩ := ih
    rw [pow_succ]
    by_cases hh : f n
    · refine ⟨2^n+j,by omega,fun k hk => ?_⟩
      rw [col_high _ _ _ hj]
      by_cases he : k=n
      · simp [he,hh]
      rw [if_neg he]
      exact h k (by omega)
    refine ⟨j,by omega,fun k hk => ?_⟩
    rw [col_low hj]
    by_cases he : k=n
    · simp [he,hh]
    rw [if_neg he]
    exact h k (by omega)

def meetBits (N : ℕ) : List ℕ → ℕ
  | [] => full N
  | x::xs => x &&& meetBits N xs

def joinBits : List ℕ → ℕ
  | [] => 0
  | x::xs => x ||| joinBits xs

theorem meet_ok (N j : ℕ) (xs : List ℕ) (hh : (meetBits N xs).testBit j = true) :
    ∀ x ∈ xs, Nat.testBit x j = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [meetBits,Nat.testBit_and,Bool.and_eq_true] at hh
    exact List.forall_mem_cons.mpr ⟨hh.1,ih hh.2⟩

theorem join_ok (j : ℕ) (xs : List ℕ) (hh : (joinBits xs).testBit j = true) :
    ∃ x ∈ xs, Nat.testBit x j = true := by
  induction xs with
  | nil => simp [joinBits] at hh
  | cons x xs ih =>
    simp only [joinBits,Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with hx|hx
    · exact ⟨x,List.mem_cons_self,hx⟩
    obtain ⟨y,hy,he⟩ := ih hx
    exact ⟨y,List.mem_cons_of_mem x hy,he⟩

end
end Leech24.Cycles
