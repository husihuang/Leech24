import Leech24.IntegerModel

/-!
# Extracting a nonnegative digit and the remaining polynomial
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
variable {P Q A B : ℤ[X]} {x y r : ℤ} {n m k : ℕ}

def bits (w : ℕ) := ((2^w : ℕ) : ℤ)
def radix (w : ℕ) := bits w + bits w

theorem bits_pos (w : ℕ) : 0 < bits w := by unfold bits; positivity
theorem radix_pos (w : ℕ) : 0 < radix w := add_pos (bits_pos w) (bits_pos w)

def unsigned (w : ℕ) : ℕ → ℤ → Bool
  | 0,_ => true
  | k+1,z => decide (z % radix w < bits w) && unsigned w k (z / radix w)

variable {w : ℕ}

theorem head_pos (hc : |x| < bits w) (hx : x % radix w < bits w) : 0 ≤ x := by
  rcases le_or_gt 0 x with h|h
  · exact h
  have hh : x % radix w = x + radix w := by
    rw [← Int.add_mul_emod_self_right x (1:ℤ) (radix w),one_mul,Int.emod_eq_of_lt]
    · rw [abs_lt] at hc
      unfold radix; omega
    omega
  rw [hh,radix] at hx
  rw [abs_lt] at hc
  omega

theorem head_tail (hc : |P.coeff 0| < bits w)
    (he : P.eval (radix w) % radix w < bits w) :
    0 ≤ P.coeff 0 ∧ P.eval (radix w) / radix w = P.divX.eval (radix w) := by
  have hr := radix_pos w
  have hh : P.eval (radix w) = P.coeff 0 + P.divX.eval (radix w) * radix w := by
    conv_lhs => rw [← divX_mul_X_add P,eval_add,eval_mul,eval_C,eval_X,add_comm]
  rw [hh,Int.add_mul_emod_self_right] at he
  have hn := head_pos hc he
  have ht : P.coeff 0 < radix w := by rw [abs_of_nonneg hn] at hc; unfold radix; omega
  rw [hh,Int.add_mul_ediv_right _ _ hr.ne',Int.ediv_eq_zero_of_lt hn ht,zero_add]
  exact ⟨hn,rfl⟩

end
end Leech24.Cert
