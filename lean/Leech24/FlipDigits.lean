import Leech24.BlockRadix

/-!
# Exact counts of subsets with a prescribed change in energy and parity
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

def flipProduct (d : Ax → ℕ) (u : ℤ) := ∏ i, (1+u*radix^d i)

def flips (d : Ax → ℕ) (z : ℤ) (j : ℕ) :=
  ((Finset.univ : Finset Ax).powerset.filter fun t => (∑ i ∈ t, d i) = j).filter
    fun t => 4 ∣ z+2*(t.card:ℤ)

theorem flipProduct_sum (d : Ax → ℕ) (u : ℤ) :
    flipProduct d u = ∑ t ∈ (Finset.univ : Finset Ax).powerset,
      u^t.card * radix^(∑ i ∈ t, d i) := by
  rw [flipProduct,Finset.prod_one_add]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum]

theorem parity_eq {z : ℤ} (hz : 2 ∣ z) (n : ℕ) :
    1 + paritySign z * (-1:ℤ)^n = if 4 ∣ z+2*(n:ℤ) then 2 else 0 := by
  rcases Nat.even_or_odd n with hn|hn
  · rw [hn.neg_one_pow]
    rw [Nat.even_iff] at hn
    unfold paritySign
    split_ifs <;> omega
  · rw [hn.neg_one_pow]
    rw [Nat.odd_iff] at hn
    unfold paritySign
    split_ifs <;> omega

theorem flip_count (d : Ax → ℕ) {z : ℤ} (hz : 2 ∣ z) (j : ℕ) :
    readDigit (selectDigits (flipProduct d 1) (flipProduct d (-1)) z) j =
    2*((flips d z j).card:ℤ) := by
  let w := fun t : Finset Ax => 1+paritySign z*(-1:ℤ)^t.card
  have hw : ∀ t ∈ (Finset.univ : Finset Ax).powerset, |w t| ≤ 2 := by
    intro t _
    rw [show w t = _ from parity_eq hz t.card]
    split <;> decide
  have he : selectDigits (flipProduct d 1) (flipProduct d (-1)) z =
      ∑ t ∈ (Finset.univ : Finset Ax).powerset, w t * radix^(∑ i ∈ t, d i) := by
    rw [selectDigits,flipProduct_sum,flipProduct_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [w,add_mul,mul_assoc]
  rw [he,readDigit_sum _ w (fun t => ∑ i ∈ t, d i) (choices_size _) hw]
  simp only [w,parity_eq hz,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,flips]
  ring

end
end Leech24.Frame
