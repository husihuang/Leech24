import Leech24.ThetaCharacter

/-!
# Extracting the required parity from a pair of integer products
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

variable {R : ZVec} {p : Choice} {D : ℕ}

def good (n D : ℕ) (R : ZVec) (p : Choice) : Prop :=
  ∀ i, extra n (R i) (p i) ≤ D

instance (n D : ℕ) (R : ZVec) (p : Choice) : Decidable (good n D R p) := by
  unfold good; infer_instance

def amplitude (n D : ℕ) (R : ZVec) (p : Choice) : ℤ :=
  if good n D R p then (radix ^ cost n R p : ℕ) else 0

theorem product (n D : ℕ) (R : ZVec) (p : Choice) :
    ∏ i, mono D (extra n (R i) (p i)) = amplitude n D R p := by
  simp only [mono,exp_eq,prod_ite_zero,mem_univ,true_implies,Nat.cast_pow,
    prod_pow_eq_pow_sum,amplitude,good,cost]

theorem all_terms (n D : ℕ) (R : ZVec) :
    ∏ i, unsigned n D (R i) = ∑ p : Choice, amplitude n D R p := by
  simp_rw [unsigned_coord]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun p _ => product n D R p

theorem signed_terms (n D : ℕ) (R : ZVec) :
    ∏ i, signed n D (R i) =
    ∑ p : Choice, character (tot (translate n R p)) * amplitude n D R p := by
  simp_rw [signed_coord]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro p _
  rw [prod_mul_distrib,product,tot_eq,char_sum]
  rfl

def parityWeight (n D : ℕ) (b : ℤ) (R : ZVec) (p : Choice) :=
  if 2 ∣ tot (translate n R p) - b ∧ good n D R p then radix ^ cost n R p else 0

def parityCount (n D : ℕ) (b : ℤ) (R : ZVec) : ℕ :=
  ((∏ i, unsigned n D (R i)) + character b * (∏ i, signed n D (R i))).toNat / 2

theorem weight_term (n D : ℕ) (b : ℤ) (R : ZVec) (p : Choice) :
    amplitude n D R p + character b * (character (tot (translate n R p)) * amplitude n D R p) =
      2 * (parityWeight n D b R p : ℤ) := by
  rw [← mul_assoc,← char_sub,character,parityWeight,amplitude]
  by_cases ht : 2 ∣ tot (translate n R p) - b
  · rw [if_pos (Int.emod_eq_zero_of_dvd ht)]
    by_cases hg : good n D R p
    · rw [if_pos hg,if_pos (And.intro ht hg),one_mul,two_mul]
    rw [if_neg hg,if_neg (fun h => hg h.2),one_mul,add_zero,Nat.cast_zero,mul_zero]
  rw [if_neg (mt Int.dvd_of_emod_eq_zero ht),if_neg (fun h : 2 ∣ tot (translate n R p)-b ∧ good n D R p => ht h.1),
    neg_one_mul,add_neg_cancel,Nat.cast_zero,mul_zero]

theorem parity_eval (n D : ℕ) (b : ℤ) (R : ZVec) :
    parityCount n D b R = ∑ p : Choice, parityWeight n D b R p := by
  rw [parityCount,all_terms,signed_terms,mul_sum,← sum_add_distrib]
  simp_rw [weight_term]
  rw [← mul_sum,← Nat.cast_sum]
  omega

end
end Leech24.Counting
