import Leech24.CodeFourier

/-!
# An extension criterion for prescribed bits
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C : BCode} {s t : Finset Ax} {c : Word}

theorem char_total (C : BCode) (s t : Finset Ax) :
    ∑ c : C, ∏ i ∈ s, (1 + spin (word t) i * spin c.val i) =
      ∑ u ∈ s.powerset, bchar u (word t) * dualSum C (word u) := by
  simp only [Finset.prod_one_add,Finset.prod_mul_distrib,dualSum,supp_word,bchar,
    Finset.mul_sum]
  rw [Finset.sum_comm]

theorem char_contribution (hC : Golay C)
    (ht : ∀ d ∈ C, supp d ⊆ s → 2 ∣ (t ∩ supp d).card) :
    0 < ∑ u ∈ s.powerset, bchar u (word t) * dualSum C (word u) := by
  have hn (u : Finset Ax) (hu : u ∈ s.powerset) :
      0 ≤ bchar u (word t) * dualSum C (word u) := by
    by_cases h : word u ∈ C
    · have he := ht _ h (by simpa using Finset.mem_powerset.mp hu)
      rw [supp_word] at he
      rw [char_meet,supp_word,(even_iff_two_dvd.mpr he).neg_one_pow,one_mul]
      exact dualSum_nonneg _ _
    rw [dualSum_off hC h,mul_zero]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hn (Finset.mem_powerset.mpr
    (Finset.empty_subset s)))
  have hz : word ∅ = 0 := supp_inj (by simp)
  rw [hz,dualSum_mem hC C.zero_mem]
  simp [bchar]

theorem spin_test (i : Ax) (x y : Word)
    (h : 1+spin x i*spin y i ≠ 0) : i ∈ supp x ↔ i ∈ supp y := by
  rcases bits_cases x i with hx|hx <;> rcases bits_cases y i with hy|hy <;>
    simp [spin,hx,hy] at h ⊢ <;> norm_num at h

theorem Golay.extend (hC : Golay C) (hs : t ⊆ s)
    (ht : ∀ d ∈ C, supp d ⊆ s → 2 ∣ (t ∩ supp d).card) :
    ∃ c ∈ C, supp c ∩ s = t := by
  have hh := char_contribution hC ht
  rw [← char_total] at hh
  have ne := Finset.exists_ne_zero_of_sum_ne_zero hh.ne'
  obtain ⟨c,_,hc⟩ := ne
  refine ⟨c.val,c.property,?_⟩
  ext i
  by_cases hi : i ∈ s
  · have hm := spin_test i (word t) c.val (fun he => hc (Finset.prod_eq_zero hi he))
    rw [supp_word] at hm
    simp [hi,hm]
  · have hn : i ∉ t := fun h => hi (hs h)
    simp [hi,hn]

end
end Leech24.Frame
