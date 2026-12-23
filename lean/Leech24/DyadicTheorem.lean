import Leech24.EmptyExterior
import Leech24.ExcludeMultiple
import Leech24.SingleExterior

/-!
# The full two-primary argument of Appendix B.5–B.7
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Real
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V}

theorem order_four (hN : ExactGrid N) (hc : 1024 ≤ Nat.card (code N))
    (ho : Nat.card (code N) < 2048 → SelfOrth N) (hF : LargeImage N F)
    (hf : frobSq F ≤ (3/4)^2) (hb : budget F < 0.745) : Doubles N := by
  intro x hx he
  obtain ⟨u,hu,_⟩ := grid_iff.mp he.2
  obtain ⟨z,hz⟩ := half_from_double hu
  have hm : red u ∈ code N := mem_code.mpr ⟨z,hz ▸ N.add_mem hx hx⟩
  have hn : red u ≠ 0 := by
    intro h
    rw [h,half_zero,zero_add] at hz
    have ht := (hN z).mp (hz ▸ N.add_mem hx hx)
    exact he.1 (grid_iff.mpr ⟨z,hz,ht⟩)
  by_cases h : red u = 1
  · exact ⟨z,h ▸ hz⟩
  have hw : BlockWord N (red u) :=
    ⟨hN,code_distance hN (ordinary_min hF hf) hF hb,hc,ho,hm,hn,h⟩
  obtain ⟨a,ha,hh⟩ := shortest_exists (base_exists hx hz)
  have ht := exclude_multiple hw hF hb ha hh
  exfalso
  rcases (show (exterior (red u) a).card = 0 ∨ (exterior (red u) a).card = 1 by omega) with ht|ht
  · exact exclude_empty hw hF hb ha (Finset.card_eq_zero.mp ht)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ht
  exact exclude_single hw hF hf hb ha hi

variable {G : Type*} [AddCommGroup G] [Fintype (twoPart G)]

theorem code_from_radical (hN : ExactGrid N) (p : Projection grid N G)
    {d ℓ : ℕ} (hd : Fintype.card (twoPart G) = 2^d)
    (hℓ : p.lifts.radical.card = 2^ℓ) (hj : 20 ≤ d+ℓ) :
    1024 ≤ Nat.card (code N) ∧ (Nat.card (code N) < 2048 → SelfOrth N) := by
  have hr : ℓ ≤ d := by
    rw [← Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2),← hd,← hℓ]
    exact Finset.card_le_univ _
  rw [hN.code_card p,Nat.card_eq_fintype_card,hd]
  constructor
  · exact Nat.pow_le_pow_right (n := 2) (by decide) (show 10 ≤ d by omega)
  intro ht
  have he : d < 11 := by
    by_contra! hn
    exact ht.not_ge (Nat.pow_le_pow_right (n := 2) (by decide) hn)
  exact hN.self_orth p (by rw [hd,hℓ,show d=ℓ by omega])

/-- No remaining auxiliary hypotheses on order, nearest representatives
or the code in the case of a quotient of cardinality 8192. -/
theorem two_primary (hN : ExactGrid N) (p : Projection grid N G)
    (hn : Nat.card G = 8192) {d ℓ : ℕ} (hd : Fintype.card (twoPart G) = 2^d)
    (hℓ : p.lifts.radical.card = 2^ℓ) (hj : 20 ≤ d+ℓ)
    (hF : LargeImage N F) (hf : frobSq F ≤ (3/4)^2) (hb : budget F < 0.745) :
    MinSq (N : Set Space) 2 ∧ GoodCode N ∧
      ∃ a, ∀ x, x ∈ N ↔ √2 • signIso a x ∈ Leech (code N) := by
  obtain ⟨hc,ho⟩ := code_from_radical hN p hd hℓ hj
  exact dyadic_conclusion p hn hN (order_four hN hc ho hF hf hb) hc hF hf hb

theorem finite_reduction [Finite G] (hN : ExactGrid N) (p : Projection grid N G)
    (hl : 6144 < Nat.card G) (hu : Nat.card G < 10240) {d ℓ : ℕ}
    (hd : Fintype.card (twoPart G) = 2^d) (hℓ : p.lifts.radical.card = 2^ℓ) (hj : 20 ≤ d+ℓ)
    (hF : LargeImage N F) (hf : frobSq F ≤ (3/4)^2) (hb : budget F < 0.745) :
    (Nat.card G = 8192 ∧ MinSq (N : Set Space) 2 ∧ GoodCode N ∧
      ∃ a, ∀ x, x ∈ N ↔ √2 • signIso a x ∈ Leech (code N)) ∨
    (Nat.card G = 7168 ∧ OddCase N 7) ∨ (Nat.card G = 9216 ∧ OddCase N 3) := by
  exact (hN.quotient_options p hl hu hd hℓ hj).imp_left
    (fun hn => ⟨hn,two_primary hN p hn hd hℓ hj hF hf hb⟩)

end
end Leech24.Frame
