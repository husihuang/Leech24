import Leech24.PositiveRadix

/-!
# Testing signed coefficient digits with a single bit mask
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial

variable {w z k : ℕ}

def mask (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (2^w) ||| ((mask w k) <<< (w+1))

def Clear (w k z : ℕ) := ∀ i : ℕ, (mask w k).testBit i = true → z.testBit i = false

theorem clear_of_bit (h : z &&& mask w k = 0) : Clear w k z := by
  intro i hi
  have hh := congrArg (fun x : ℕ => x.testBit i) h
  simpa only [Nat.testBit_and,hi,Bool.and_true,Nat.zero_testBit] using hh

theorem Clear.next (h : Clear w (k+1) z) : Clear w k (z >>> (w+1)) := by
  intro i hi
  rw [Nat.testBit_shiftRight]
  apply h
  rw [mask,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Nat.add_sub_cancel_left,hi]
  simp

theorem Clear.head (h : Clear w (k+1) z) : z % 2^(w+1) < 2^w := by
  have hh := h w (by rw [mask,Nat.testBit_or,Nat.testBit_two_pow]; simp)
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at hh
  have hv : z / 2^w % 2 = 0 := by omega
  rw [Nat.mod_pow_succ,hv,mul_zero,add_zero]
  exact Nat.mod_lt _ (by positivity)

theorem Clear.unsigned (h : Clear w k z) : Cert.unsigned w k (z:ℤ) = true := by
  have he : radix w = ((2^(w+1):ℕ):ℤ) := by unfold radix bits; rw [pow_succ,mul_two,Nat.cast_add]
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have hn := ih h.next
    rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv,← he] at hn
    rw [Cert.unsigned,hn,Bool.and_true,decide_eq_true_eq,he,← Int.natCast_emod,bits]
    exact_mod_cast h.head

def Code.fast (w : ℕ) (a : Code) :=
  decide (a.bound < bits w) && decide (0 ≤ a.value) &&
    decide (a.value.toNat &&& mask w (a.degree+1) = 0)

theorem Code.test_of_fast {a : Code} (hc : a.fast w = true) : a.test w = true := by
  simp only [fast,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hd := (clear_of_bit hc.2).unsigned
  rw [Int.toNat_of_nonneg hc.1.2] at hd
  rw [test,hd,Bool.and_true,decide_eq_true_eq]
  exact hc.1.1

end
end Leech24.Cert
