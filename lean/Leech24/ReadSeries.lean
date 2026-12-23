import Leech24.ShellSeriesNat
import Leech24.HistogramDigit

/-!
# Recovering geometric shell cardinalities from a packed integer
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

def modulus (n K : ℕ) := exponent (index n K + 1)
def extract (n k z : ℕ) := z / exponent (index n k) % radix

theorem extract_mod (n : ℕ) (hk : k ≤ K) (z : ℕ) :
    extract n k (z % modulus n K) = extract n k z := by
  rw [extract,extract,modulus,exp_eq,exp_eq,← Nat.mod_mul_right_div_self,
    ← Nat.mod_mul_right_div_self,← pow_succ]
  have he : index n k+1 ≤ index n K+1 := by unfold index; omega
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ he)]

theorem extract_eq [NeZero n] (C : ZVec) (hk : k ≤ K) (hK : K ≤ n) :
    extract n k (series n K C) = (sphere n C k).ncard := by
  let s := univ.filter (included n K C)
  let t := s.filter fun u => degree n C u = index n k
  have hs : s.card < radix := lt_of_le_of_lt (card_le_univ s) family_size
  have he : (t : Set Input) = {u | Test n C k u} := by
    ext u
    simp only [t,s,mem_coe,mem_filter,mem_univ,true_and,Set.mem_setOf_eq,
      test_iff (NeZero.pos n) hk C]
  have ht := addresses (n := n) C (hk.trans hK)
  rw [extract,exp_eq,series_eq,← sum_filter,carry_free _ _ _ hs]
  change t.card = _
  rw [← Set.ncard_coe_finset,he,← ht.image_eq,Set.ncard_image_of_injOn ht.injOn]

end
end Leech24.Counting
