import Leech24.CodeRadical
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The genuine quotient has just two odd-order alternatives
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {G : Type*} [AddCommGroup G] {N : Submodule ℤ Space}

theorem projected_order (p : Projection grid N G) (x : N) :
    OrderGrid x.val (addOrderOf (p.π x) : ℤ) := by
  intro a
  rw [addOrderOf_dvd_iff_zsmul_eq_zero,← map_zsmul,p.kernel]
  rfl

theorem exists_order [Finite G] (p : Projection grid N G) (r : ℕ)
    (hr : Nat.Prime r) (hd : r ∣ Nat.card G) :
    ∃ g ∈ N, OrderGrid g (r:ℤ) := by
  letI := Fintype.ofFinite G
  letI : Fact (Nat.Prime r) := ⟨hr⟩
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card r hd
  obtain ⟨v,hv⟩ := p.onto x
  have hh := projected_order p v
  rw [hv,hx] at hh
  exact ⟨v,v.property,hh⟩

def OddCase (N : Submodule ℤ Space) (r : ℤ) :=
  SelfOrth N ∧ Nat.card (code N) = 1024 ∧ ∃ g ∈ N, OrderGrid g r

variable [Finite G] [Fintype (twoPart G)] (hN : ExactGrid N) (p : Projection grid N G)

include hN p in
theorem ExactGrid.odd_case {r : ℕ} (hr : Nat.Prime r) (hd : r ∣ Nat.card G)
    (h₁ : Fintype.card (twoPart G) = 2^10) (h₂ : p.lifts.radical.card = 2^10) :
    OddCase N (r:ℤ) := by
  have hc : Nat.card (code N) = 1024 := by
    rw [hN.code_card p,Nat.card_eq_fintype_card,h₁]; decide
  exact ⟨hN.self_orth p (h₂.trans h₁.symm),hc,exists_order p r hr hd⟩

include hN in
theorem ExactGrid.quotient_options {d ℓ : ℕ} (hl : 6144 < Nat.card G)
    (hu : Nat.card G < 10240) (hd : Fintype.card (twoPart G) = 2^d)
    (hℓ : p.lifts.radical.card = 2^ℓ) (hj : 20 ≤ d+ℓ) :
    Nat.card G = 8192 ∨ (Nat.card G = 7168 ∧ OddCase N 7) ∨
      (Nat.card G = 9216 ∧ OddCase N 3) := by
  have hcard := (twoPart G).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card,hd] at hcard
  have hr : ℓ ≤ d := by
    rw [← Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2),← hd,← hℓ]
    exact Finset.card_le_univ _
  rcases (quotient_range hl hu hcard hr hj).2 with ⟨h,rfl,rfl⟩|h|⟨h,rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨h,hN.odd_case p (r := 7) (by decide) (by rw [h]; decide) hd hℓ⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨h,hN.odd_case p (r := 3) (by decide) (by rw [h]; decide) hd hℓ⟩)

end
end Leech24.Frame
