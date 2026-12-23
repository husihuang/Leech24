import Std

/-!
# Index restrictions in Sections 4 and 7

This file uses only natural number arithmetic. Here n is the order of N/D,
d is the dimension of its two-torsion, and ℓ is the radical dimension.
The geometric bounds and the argument excluding small d + ℓ are separate.
-/

namespace Leech24

/-- The parity deduction after (20), with truncated subtraction made explicit. -/
theorem index_even (d ℓ : Nat) (hr : ℓ ≤ d) (he : (d - ℓ) % 2 = 0) :
    (d + ℓ) % 2 = 0 := by
  omega

theorem quotient_range {n d ℓ : Nat} (hl : 6144 < n) (hu : n < 10240)
    (hd : 2^d ∣ n) (hr : ℓ ≤ d) (hj : 20 ≤ d + ℓ) :
    (10 ≤ d ∧ d ≤ 13) ∧
    ((n = 7168 ∧ d = 10 ∧ ℓ = 10) ∨ n = 8192 ∨
     (n = 9216 ∧ d = 10 ∧ ℓ = 10)) := by
  have ten : 10 ≤ d := by omega
  have powDiv (k : Nat) (hk : k ≤ d) : 2^k ∣ n :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) hd
  have top : d ≤ 13 := by
    apply Nat.le_of_not_lt
    intro h
    have h14 := powDiv 14 h
    change 16384 ∣ n at h14
    omega
  have h10 := powDiv 10 ten
  change 1024 ∣ n at h10
  by_cases h11 : 11 ≤ d
  · have t := powDiv 11 h11
    change 2048 ∣ n at t
    omega
  · omega

/-- Divisibility by three or seven need only be excluded for a
ten-dimensional self-orthogonal code. -/
theorem quotient_order {n d ℓ : Nat} (hl : 6144 < n) (hu : n < 10240)
    (hd : 2^d ∣ n) (hr : ℓ ≤ d) (hj : 20 ≤ d + ℓ)
    (no3 : d = 10 → ℓ = d → ¬ 3 ∣ n)
    (no7 : d = 10 → ℓ = d → ¬ 7 ∣ n) :
    n = 8192 := by
  rcases (quotient_range hl hu hd hr hj).2 with ⟨e, h, r⟩ | e | ⟨e, h, r⟩
  · have f := no7 h (r.trans h.symm)
    omega
  · exact e
  · have f := no3 h (r.trans h.symm)
    omega

/-- The exact check in the limiting row of Table 6, in units of 10⁻¹¹. -/
theorem closest_row :
    (102098747062 - 87350752186 - 130135 : Nat) =
      (6517880743 + 4903582435 + 142257542 + 2529716232 +
       20372439 + 15581519 + 43468681 + 10847901) + 564157249 := by
  decide

end Leech24
