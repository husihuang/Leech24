import Leech24.OddReduction
import Leech24.ThreePrices
import Leech24.SevenPrices

/-!
# The finite quotient theorem (B1) with all certificates discharged
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Real

theorem verified_three : ThreeTables := ⟨@small_three,@large_three⟩
theorem verified_seven : SevenTable := @seven_all

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup G] [Finite G] [Fintype (twoPart G)]
  {N : Submodule ℤ Space} {L : Submodule ℤ V}
  {P : Space ≃L[ℝ] V} {F : Space →ₗ[ℝ] V}

theorem equation_B1 (hN : ExactGrid N) (proj : Projection grid N G)
    (hl : 6144 < Nat.card G) (hu : Nat.card G < 10240)
    {d ℓ : ℕ} (hd : Fintype.card (twoPart G) = 2^d)
    (hℓ : proj.lifts.radical.card = 2^ℓ) (hj : 20 ≤ d+ℓ)
    (hF : LargeImage N F) (hw : MetricWindow F)
    (ha : ∀ i, ¬ Dual N ((2:ℝ) • basisVec i)) :
    Nat.card G = 8192 ∧ MinSq (N : Set Space) 2 ∧ GoodCode N ∧
      ∃ a, ∀ x, x ∈ N ↔ √2 • signIso a x ∈ Leech (code N) :=
  reduce_B1 verified_three verified_seven hN proj hl hu hd hℓ hj hF hw ha

theorem finite_quotient_theorem [FiniteDimensional ℝ V] [DiscreteTopology L]
    (h : Represents N P L) (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hN : ExactGrid N) (proj : Projection grid N G)
    (hl : 6144 < Nat.card G) (hu : Nat.card G < 10240)
    {d ℓ : ℕ} (hd : Fintype.card (twoPart G) = 2^d)
    (hℓ : proj.lifts.radical.card = 2^ℓ) (hj : 20 ≤ d+ℓ)
    (hw : MetricWindow P.toLinearMap) :
    Nat.card G = 8192 ∧ MinSq (N : Set Space) 2 ∧ GoodCode N ∧
      ∃ a, ∀ x, x ∈ N ↔ √2 • signIso a x ∈ Leech (code N) :=
  equation_B1 hN proj hl hu hd hℓ hj (h.large hm) hw (h.no_axis hN hm hc hw)

end
end Leech24.Frame
