import Leech24.DualLattice

/-!
# Simultaneous kernel and image bounds for binary labels
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

theorem count_hom (f : X →+ Y) :
    Nat.card X = Nat.card f.range * Nat.card f.ker := by
  have he := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rwa [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv] at he

theorem restrict_ker [Finite X] (f : X →+ Y) (A : AddSubgroup X) :
    Nat.card (f.restrict A).ker ≤ Nat.card f.ker := by
  let φ : (f.restrict A).ker → f.ker := fun x => ⟨x.val.val,x.property⟩
  exact Nat.card_le_card_of_injective φ
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : f.ker => x.val) h)))

theorem choose_code (A : AddSubgroup Word) {n : ℕ} (ha : 2^n ≤ Nat.card A) :
    ∃ B : BCode, Nat.card B = 2^n ∧ ∀ x ∈ B, x ∈ A := by
  let S : BCode := AddSubgroup.toZModSubmodule 2 A
  have he : Nat.card S = 2^finrank (ZMod 2) S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card]
  have ht : n ≤ finrank (ZMod 2) S :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((show 2^n ≤ Nat.card S from ha).trans he.le)
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank ht
  have hi := hf.map' S.subtype (LinearMap.ker_eq_bot.mpr S.injective_subtype)
  refine ⟨Submodule.span (ZMod 2) (Set.range (S.subtype ∘ f)),?_,?_⟩
  · rw [Module.natCard_eq_pow_finrank (K := ZMod 2),finrank_span_eq_card hi,
      Fintype.card_fin,Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card]
  change Submodule.span (ZMod 2) (Set.range (S.subtype ∘ f)) ≤ S
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (f i).property)

theorem enough_labels [Finite X] [Finite Y] (f : X →+ Word) (g : X →+ Y)
    {d ℓ : ℕ} (hx : Nat.card X = 2^24) (hy : Nat.card Y = 2^ℓ)
    (hf : Nat.card f.ker ≤ 2^d) (hj : d+ℓ ≤ 24) :
    ∃ B : BCode, Nat.card B = 2^(24-(d+ℓ)) ∧
      ∀ b ∈ B, ∃ a : X, g a = 0 ∧ f a = b := by
  have hg : Nat.card g.range ≤ 2^ℓ := hy ▸
    Nat.card_le_card_of_injective (fun x : g.range => (x.val : Y)) Subtype.val_injective
  have hh : 2^(24-(d+ℓ)) ≤ Nat.card (f.restrict g.ker).range := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^(d+ℓ))
    rw [← pow_add,Nat.sub_add_cancel hj,← hx,count_hom g,count_hom (f.restrict g.ker),
      pow_add,mul_comm (Nat.card g.range),← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((restrict_ker f _).trans hf)) hg
  obtain ⟨B,hB,h⟩ := choose_code _ hh
  refine ⟨B,hB,fun b hb => ?_⟩
  obtain ⟨a,ha⟩ := h b hb
  exact ⟨a.val,a.property,ha⟩

end
end Leech24.Intermediate
