import Leech24.ExcludeEight
import Mathlib.LinearAlgebra.Quotient.Card

/-!
# Shortening, projection and the syndrome space
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



abbrev BCode := Submodule (ZMod 2) Word

def restrictWord (s : Finset Ax) (C : BCode) : C →ₗ[ZMod 2] (s → ZMod 2) where
  toFun c i := c.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Short (C : BCode) (s : Finset Ax) : BCode where
  carrier := {c | c ∈ C ∧ supp c ⊆ s}
  zero_mem' := ⟨C.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hs⟩ ⟨hy,ht⟩
    refine ⟨C.add_mem hx hy,?_⟩
    rw [show x + y = x-y by rw [sub_eq_add_neg,neg_word]]
    exact (sub_supp _ _).trans (Finset.union_subset hs ht)
  smul_mem' := by
    rintro a x ⟨hx,hs⟩
    refine ⟨C.smul_mem _ hx,?_⟩
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with h|h
    · simp [h]
    · rwa [h,one_smul]

variable {C : BCode} {r s : Finset Ax} {c : Word}

theorem mem_short : c ∈ Short C s ↔ c ∈ C ∧ supp c ⊆ s := Iff.rfl

theorem coord_supp {i : Ax} : i ∈ supp c ↔ c i ≠ 0 := by simp [supp]

theorem restrict_zero {x : C} : restrictWord r C x = 0 ↔ supp x.val ∩ r = ∅ := by
  rw [← Finset.disjoint_iff_inter_eq_empty,Finset.disjoint_left]
  constructor
  · intro h i hi hr
    exact (coord_supp.mp hi) (congrFun h ⟨i,hr⟩)
  · intro h
    ext i
    exact by_contra fun hn => h (coord_supp.mpr hn) i.property

abbrev Syndrome (C : BCode) (r : Finset Ax) := (r → ZMod 2) ⧸ LinearMap.range (restrictWord r C)

def syndrome (C : BCode) (r : Finset Ax) := (LinearMap.range (restrictWord r C)).mkQ

theorem syndrome_zero {x : r → ZMod 2} :
    syndrome C r x = 0 ↔ ∃ c ∈ C, ∀ i : r, c i.val = x i := by
  rw [syndrome,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨c,hc⟩ => ⟨_,c.property,congrFun hc⟩,fun ⟨c,hc,he⟩ => ⟨⟨c,hc⟩,funext he⟩⟩

theorem syndrome_card (C : BCode) (r : Finset Ax) :
    Nat.card (Syndrome C r) * Nat.card C =
      2^r.card * Nat.card (LinearMap.ker (restrictWord r C)) := by
  let f := restrictWord r C
  have he := (LinearMap.ker f).card_eq_card_quotient_mul_card
  rw [Nat.card_congr (LinearMap.quotKerEquivRange f).toEquiv] at he
  have hh := (LinearMap.range f).card_eq_card_quotient_mul_card
  rw [show Nat.card (r → ZMod 2) = 2^r.card by
    simp [Nat.card_eq_fintype_card,ZMod.card]] at hh
  change Nat.card (_ ⧸ LinearMap.range f) * Nat.card C = 2^r.card * Nat.card (LinearMap.ker f)
  rw [he,hh]; ring

theorem short_syndrome (ht : ∀ x ∈ C, supp x ∩ r = ∅ ↔ supp x ⊆ s) :
    Nat.card (Syndrome C r) * Nat.card C = 2^r.card * Nat.card (Short C s) := by
  let e : LinearMap.ker (restrictWord r C) ≃ Short C s := {
    toFun x := ⟨x.val.val,x.val.property,(ht _ x.val.property).mp
      (restrict_zero.mp (LinearMap.mem_ker.mp x.property))⟩
    invFun x := ⟨⟨x.val,x.property.1⟩,LinearMap.mem_ker.mpr
      (restrict_zero.mpr ((ht _ x.property.1).mpr x.property.2))⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [syndrome_card,Nat.card_congr e]

end
end Leech24.Frame
