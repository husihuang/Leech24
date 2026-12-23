import Leech24.CharacterTests
import Leech24.EffectiveCode

/-!
# Two independent signs on the shortened code
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {N : Submodule ℤ Space} {C : BCode}

theorem bitH_sum (hN : ExactGrid N) (σ : Finset Ax) (c d : code N) :
    2 ∣ (bitH σ (c+d):ℤ) - bitH σ c - bitH σ d := by
  have hh := hN.height_add c d
  unfold heightBit at hh
  rw [← Int.cast_add,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at hh
  norm_num at hh
  have he : 2 ∣ (∑ i ∈ σ, bits (c+d).val i) -
      (∑ i ∈ σ, bits c.val i) - ∑ i ∈ σ, bits d.val i := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have hr := congrFun (bits_add c.val d.val) i
    simp only [Pi.add_apply] at hr
    rw [Submodule.coe_add]
    omega
  have h₀ := bitH_mod σ c
  have h₁ := bitH_mod σ d
  have h₂ := bitH_mod σ (c+d)
  unfold corrHeight at h₀ h₁ h₂
  omega

theorem bitH_zero (hN : ExactGrid N) (σ : Finset Ax) : bitH σ (0:code N) = 0 := by
  have he := bitH_sum hN σ 0 0
  rw [zero_add] at he
  have hh := bitH_cases σ (0:code N)
  omega

theorem half_add_even (hN : ExactGrid N) (hs : SelfOrth N) (c d : code N) :
    2 ∣ (((supp (c+d).val).card/2:ℕ):ℤ) -
      ((supp c.val).card/2:ℕ) - ((supp d.val).card/2:ℕ) := by
  have hu := hN.even_wt c.property
  have hv := hN.even_wt d.property
  have he := wt_add c.val d.val
  have hm := hs _ c.property _ d.property
  rw [wt_card] at hu hv
  simp only [wt_card] at he
  rw [Submodule.coe_add]
  omega

theorem minus_pow {a b : ℕ} (h : 2 ∣ (a:ℤ)-b) : (-1:ℝ)^a = (-1:ℝ)^b := by
  rcases Nat.even_or_odd a with ha|ha
  · have hb : Even b := by rw [Nat.even_iff] at ha ⊢; omega
    rw [ha.neg_one_pow,hb.neg_one_pow]
  · have hb : Odd b := by rw [Nat.odd_iff] at ha ⊢; omega
    rw [ha.neg_one_pow,hb.neg_one_pow]

theorem tag_char (hN : ExactGrid N) (hs : SelfOrth N) (hC : C ≤ code N)
    (σ : Finset Ax) (u v : ℕ) :
    Char (fun c : C => (tagSign u v (bitH σ (Submodule.inclusion hC c))
      (supp c.val).card:ℝ)) := by
  intro c d
  let f := Submodule.inclusion hC
  have he := dvd_add (dvd_mul_of_dvd_right (bitH_sum hN σ (f c) (f d)) (u:ℤ))
    (dvd_mul_of_dvd_right (half_add_even hN hs (f c) (f d)) (v:ℤ))
  rw [← map_add] at he
  simp only [tagSign,Int.cast_pow,Int.cast_neg,Int.cast_one,← pow_add]
  refine minus_pow ?_
  push_cast
  convert he using 1
  change (u:ℤ)*bitH σ (f (c+d)) + (v:ℤ)*((supp (f (c+d)).val).card/2:ℕ) -
    ((u:ℤ)*bitH σ (f c) + (v:ℤ)*((supp (f c).val).card/2:ℕ) +
    ((u:ℤ)*bitH σ (f d) + (v:ℤ)*((supp (f d).val).card/2:ℕ))) = _
  ring

theorem inside_positive (hN : ExactGrid N) (hs : SelfOrth N) (hC : C ≤ code N)
    (σ : Finset Ax) (u v j : ℕ) :
    0 ≤ ∑ c : C, tagSign u v (bitH σ (Submodule.inclusion hC c)) (supp c.val).card *
      kr (effective C).card (supp c.val).card j := by
  have ht := (extend_tests (tag_char hN hs hC σ u v).positive (effective C) j).sum
  apply (Int.cast_nonneg (R := ℝ)).mp
  simp only [Int.cast_sum,Int.cast_mul]
  have he (c : C) : (kr (effective C).card (supp c.val).card j:ℝ) =
      blockK (effective C) j c.val := by rw [← effective_width c,kr_cast]
  simp only [he]
  exact ht

end
end Leech24.Frame
