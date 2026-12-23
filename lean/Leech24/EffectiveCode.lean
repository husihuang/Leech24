import Leech24.BlockWeights

/-!
# Effective support and the exact balance identity (B8)
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def effective (C : BCode) : Finset Ax := Finset.univ.filter (fun i => ∃ c : C, c.val i ≠ 0)

theorem effective_mem {C : BCode} {i : Ax} :
    i ∈ effective C ↔ ∃ c : C, c.val i ≠ 0 := by simp [effective]

theorem supp_effective {C : BCode} (c : C) : supp c.val ⊆ effective C :=
  fun _ hi => effective_mem.mpr ⟨c,coord_supp.mp hi⟩

theorem effective_subset {C : BCode} {s : Finset Ax} :
    effective C ⊆ s ↔ ∀ c : C, supp c.val ⊆ s := by
  refine ⟨fun h c => (supp_effective c).trans h,fun h i hi => ?_⟩
  obtain ⟨c,hc⟩ := effective_mem.mp hi
  exact h c (coord_supp.mpr hc)

theorem effective_width {C : BCode} (c : C) : width c.val (effective C) = (supp c.val).card :=
  congrArg Finset.card (Finset.inter_eq_left.mpr (supp_effective c))

theorem effective_spin (C : BCode) {i : Ax} (hi : i ∈ effective C) :
    ∑ x : C, spin x.val i = 0 := by
  obtain ⟨c,hc⟩ := effective_mem.mp hi
  have hh : spin c.val i = -1 := by norm_num [spin,bit_eq_one.mpr hc]
  have he : ∑ x : C, spin (x+c).val i = ∑ x : C, spin x.val i :=
    Equiv.sum_comp (Equiv.addRight c) (fun x : C => spin x.val i)
  simp only [Submodule.coe_add,spin_mul,hh,mul_neg_one,Finset.sum_neg_distrib] at he
  linarith

theorem effective_balance (C : BCode) :
    ∑ c : C, (2*((supp c.val).card:ℤ)-(effective C).card) = 0 := by
  have hh : ∑ c : C, blockSum (effective C) c.val = 0 := by
    unfold blockSum
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun _ hi => effective_spin C hi
  have he (c : C) :
      ((2*((supp c.val).card:ℤ)-(effective C).card:ℤ):ℝ) = -blockSum (effective C) c.val := by
    rw [blockSum_eq (supp_effective c),wt_card]
    push_cast
    ring
  apply (Int.cast_injective (α := ℝ))
  rw [Int.cast_sum,Int.cast_zero]
  simp only [he,Finset.sum_neg_distrib,hh,neg_zero]

end
end Leech24.Frame
