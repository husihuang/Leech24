import Leech24.BalancedDigits
import Leech24.BlockWeights

/-!
# A signed radix evaluation of every binary block polynomial
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

theorem choices_size (s : Finset Ax) : s.powerset.card ≤ 2^24 := by
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) (by simpa [Ax] using Finset.card_le_univ s)

@[to_additive]
theorem block_prod {M : Type*} [CommMonoid M] (s : Finset Ax) (c : Word)
    (f : Ax → M) (a b : M)
    (h₀ : ∀ i ∈ s, bits c i = 0 → f i = a)
    (h₁ : ∀ i ∈ s, bits c i = 1 → f i = b) :
    ∏ i ∈ s, f i = a^(s.card-width c s) * b^width c s := by
  let t := supp c ∩ s
  have h : t ⊆ s := Finset.inter_subset_right
  rw [← Finset.prod_sdiff h]
  have hu : ∏ i ∈ s \ t, f i = ∏ _i ∈ s \ t, a := by
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    exact h₀ i hi (bit_eq_zero.mpr (by_contra fun he =>
      hn (Finset.mem_inter.mpr ⟨coord_supp.mpr he,hi⟩)))
  have hv : ∏ i ∈ t, f i = ∏ _i ∈ t, b := by
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨hm,hi⟩ := Finset.mem_inter.mp hi
    exact h₁ i hi (bit_eq_one.mpr (coord_supp.mp hm))
  rw [hu,hv,Finset.prod_const,Finset.prod_const,Finset.card_sdiff_of_subset h]
  rfl

def zchar (t : Finset Ax) (c : Word) := ∏ i ∈ t, (1-2*bits c i)

theorem zchar_cast (t : Finset Ax) (c : Word) : (zchar t c:ℝ) = bchar t c := by
  simp [zchar,bchar,spin]

theorem zchar_bound (t : Finset Ax) (c : Word) : |zchar t c| ≤ 2 := by
  have hh : (|(zchar t c:ℝ)|) ≤ 2 := by rw [zchar_cast]; rcases bchar_cases t c with h|h <;> norm_num [h]
  exact_mod_cast hh

theorem rawK_eq (s : Finset Ax) (c : Word) :
    rawK s.card (width c s) = ∑ t ∈ s.powerset, zchar t c * radix^t.card := by
  have he := block_prod s c (fun i => 1+(1-2*bits c i)*radix) (1+radix) (1-radix)
    (fun i _ h => by dsimp; rw [h]; ring) (fun i _ h => by dsimp; rw [h]; ring)
  rw [rawK,← he,Finset.prod_one_add]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,zchar]

theorem kr_cast (s : Finset Ax) (c : Word) (j : ℕ) :
    (kr s.card (width c s) j:ℝ) = blockK s j c := by
  rw [kr,rawK_eq,readDigit_sum _ (fun t => zchar t c) Finset.card (choices_size s)
    (fun t _ => zchar_bound t c)]
  have he : s.powerset.filter (fun t => t.card = j) = s.powersetCard j := by
    ext t
    simp [Finset.mem_powersetCard]
  rw [he,Int.cast_sum]
  exact Finset.sum_congr rfl fun t _ => zchar_cast t c

end
end Leech24.Frame
