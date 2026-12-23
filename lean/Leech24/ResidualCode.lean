import Leech24.EffectiveCode

/-!
# Projecting off the support of a minimum word
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def projectCode (C : BCode) (a : Word) : C →ₗ[ZMod 2] Word where
  toFun c := trim (supp a)ᶜ c.val
  map_add' c d := trim_add _ c.val d.val
  map_smul' k c := by
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) k with h|h
    · ext; simp [h,trim]
    · simp [h]

def residual (C : BCode) (a : Word) : BCode := LinearMap.range (projectCode C a)
def Minimal (C : BCode) (a : Word) :=
  a ∈ C ∧ a ≠ 0 ∧ ∀ x ∈ C, x ≠ 0 → (supp a).card ≤ (supp x).card

variable {C : BCode} {a : Word}

theorem minimal_exists (hb : 2 ≤ Nat.card C) : ∃ a, Minimal C a := by
  rw [Nat.card_eq_fintype_card] at hb
  haveI : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c,hc⟩ := exists_ne (0:C)
  let u : Finset C := Finset.univ.erase 0
  have hu : u.Nonempty := ⟨c,Finset.mem_erase.mpr ⟨hc,Finset.mem_univ _⟩⟩
  obtain ⟨x,hx,ht⟩ := Finset.exists_min_image u (fun c => (supp c.val).card) hu
  refine ⟨x.val,x.property,fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h),?_⟩
  intro y hy hn
  exact ht ⟨y,hy⟩ (Finset.mem_erase.mpr
    ⟨fun he => hn (congrArg Subtype.val he),Finset.mem_univ _⟩)

theorem residual_kernel (hm : Minimal C a) : Nat.card (LinearMap.ker (projectCode C a)) ≤ 2 := by
  let K := LinearMap.ker (projectCode C a)
  have he (x : K) (hn : x ≠ 0) : x.val.val = a := by
    have hx : trim (supp a)ᶜ x.val.val = 0 := LinearMap.mem_ker.mp x.property
    have hs : supp x.val.val ⊆ supp a := by
      rw [← outside_iff,← trim_supp,hx,supp_zero]
    exact supp_inj (Finset.eq_of_subset_of_card_le hs
      (hm.2.2 _ x.val.property (fun h => hn (Subtype.ext (Subtype.ext h)))))
  have hj : Function.Injective (fun x : K => decide (x = 0)) := by
    intro x y h
    by_cases hx : x=0
    · simpa [hx,eq_comm] using h
    have hy : y ≠ 0 := by intro h₀; simp [h₀,hx] at h
    exact Subtype.ext (Subtype.ext ((he _ hx).trans (he _ hy).symm))
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective _ hj).trans (by decide)

theorem residual_size (hm : Minimal C a) : Nat.card C ≤ Nat.card (residual C a)*2 := by
  let f := projectCode C a
  have he := (LinearMap.ker f).card_eq_card_quotient_mul_card
  rw [Nat.card_congr (LinearMap.quotKerEquivRange f).toEquiv] at he
  rw [he,mul_comm]
  exact Nat.mul_le_mul_left _ (residual_kernel hm)

theorem residual_length (hm : Minimal C a) :
    (effective (residual C a)).card + (supp a).card ≤ (effective C).card := by
  have hs : effective (residual C a) ⊆ effective C \ supp a := by
    refine effective_subset.mpr fun c => ?_
    obtain ⟨x,hx⟩ := c.property
    rw [← hx]
    change supp (trim (supp a)ᶜ x.val) ⊆ _
    rw [trim_supp]
    intro i hi
    obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_sdiff.mpr ⟨supp_effective x hu,Finset.mem_compl.mp hv⟩
  have hh : supp a ⊆ effective C := supp_effective (⟨a,hm.1⟩ : C)
  have he := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset hh] at he
  have := Finset.card_le_card hh
  omega

end
end Leech24.Frame
