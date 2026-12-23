import Leech24.UnsignedDigits

/-!
# A kernel check for nonnegative coefficients
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
variable {P Q A B : ℤ[X]} {x y r : ℤ} {n m k : ℕ}

variable {w : ℕ}

theorem unsigned_sound (hc : ∀ i, |P.coeff i| < bits w)
    (he : unsigned w n (P.eval (radix w)) = true)
    (k : ℕ) (hk : k < n) : 0 ≤ P.coeff k := by
  induction n generalizing P k with
  | zero => omega
  | succ n ih =>
    rw [unsigned,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨hp,ht⟩ := head_tail (hc 0) he.1
    cases k with
    | zero => exact hp
    | succ k =>
      rw [ht] at he
      rw [← coeff_divX]
      exact ih (fun i => by rw [coeff_divX]; exact hc _) he.2 k (by omega)

namespace Code
variable {a : Code} {f : ℝ → ℝ}

def test (w : ℕ) (a : Code) := decide (a.bound < bits w) && unsigned w (a.degree+1) a.value

theorem Sound.nonneg (h : Sound (radix w) a P) (ht : test w a = true) (n : ℕ) :
    0 ≤ P.coeff n := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,← h.at_radix] at ht
  by_cases hn : n ≤ a.degree
  · exact unsigned_sound (fun k => lt_of_le_of_lt (h.coeff_bound k) ht.1) ht.2 _ (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (not_le.mp hn))]

theorem Models.nonneg (h : Models (radix w) a f) (ht : test w a = true) {t : ℝ} (hx : 0 ≤ t) :
    0 ≤ f t := by
  obtain ⟨P,hp,he⟩ := h
  rw [← he,eval₂_eq_sum_range]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (Int.cast_nonneg.mpr (hp.nonneg ht i)) (pow_nonneg hx _)

end Code

end
end Leech24.Cert
