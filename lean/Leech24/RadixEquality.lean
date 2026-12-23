import Leech24.EncodedPoly

/-!
# A single large integer evaluation certifies polynomial equality
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
variable {P Q A B : ℤ[X]} {x y r : ℤ} {n m k : ℕ}

theorem vanishing (hr : 0 < r) (hc : ∀ i, |P.coeff i| < r) (h : P.eval r = 0) : P = 0 := by
  ext n
  rw [coeff_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd : r^(n+1) ∣ P.eval r - P.coeff n * r^n := by
      let N := P.natDegree+n+1
      have hn : n ∈ Finset.range N := Finset.mem_range.mpr (by unfold N; omega)
      rw [eval_eq_sum_range' (n := N) (by unfold N; omega),
        ← Finset.sum_erase_add _ _ hn,add_sub_cancel_right]
      apply Finset.dvd_sum
      intro i hi
      by_cases he : i < n
      · rw [ih i he,zero_mul]; exact dvd_zero _
      have hh := (Finset.mem_erase.mp hi).1
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    rw [h,zero_sub,dvd_neg,pow_succ,mul_comm (P.coeff n)] at hd
    have hh := (mul_dvd_mul_iff_left (pow_pos hr n).ne').mp hd
    by_contra hn
    exact (not_le.mpr (hc n)) (Int.le_of_dvd (abs_pos.mpr hn) (by
      rw [abs_eq_max_neg]
      rcases le_total (P.coeff n) (-P.coeff n) with ht|ht
      · rwa [max_eq_right ht,dvd_neg]
      rwa [max_eq_left ht]))

namespace Code
variable {a b : Code}

def agree (r : ℤ) (a b : Code) : Bool :=
  decide (0 < r) && decide (a.bound+b.bound < r) && decide (a.value = b.value)

theorem Sound.eq (h : Sound r a P) (g : Sound r b Q)
    (he : agree r a b = true) : P = Q := by
  simp only [agree,Bool.and_eq_true,decide_eq_true_eq] at he
  apply sub_eq_zero.mp
  exact vanishing he.1.1 (fun k => lt_of_le_of_lt ((h.sub g).coeff_bound k) he.1.2)
    (by rw [eval_sub,h.at_radix,g.at_radix,he.2,sub_self])

end Code

end
end Leech24.Cert
