import Leech24.FiniteTheorem
import Leech24.LeechIdentification

/-!
# Identification of the deformed lattice with the fixed polynomial model
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Real
variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup G] [Finite G] [Fintype (twoPart G)]
  {N : Submodule ℤ Space} {L : Submodule ℤ V} {P : Space ≃L[ℝ] V}

def Carries (T : Space ≃L[ℝ] V) (L : Submodule ℤ V) :=
  ∀ x, x ∈ Standard.Λ ↔ T x ∈ L

theorem identify_transformed (h : Represents N P L) (U : Space ≃ₗᵢ[ℝ] Space)
    (hu : ∀ x, x ∈ N ↔ √2 • U x ∈ Standard.Λ) :
    Carries (U.symm.toContinuousLinearEquiv.trans P) L := by
  intro y
  let x := (√2)⁻¹ • U.symm y
  have he : √2 • U x = y := by
    unfold x
    rw [map_smul,U.apply_symm_apply,smul_inv_smul₀ (by positivity)]
  have hg : √2 • P x = P (U.symm y) := by
    unfold x
    rw [map_smul,smul_inv_smul₀ (by positivity)]
  change y ∈ Standard.Λ ↔ P (U.symm y) ∈ L
  exact (show y ∈ Standard.Λ ↔ x ∈ N by rw [hu,he]).trans
    (show x ∈ N ↔ P (U.symm y) ∈ L by rw [h,hg])

theorem frame_recognition [FiniteDimensional ℝ V] [DiscreteTopology L]
    (h : Represents N P L) (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hN : ExactGrid N) (proj : Projection grid N G)
    (hl : 6144 < Nat.card G) (hu : Nat.card G < 10240)
    {d ℓ : ℕ} (hd : Fintype.card (twoPart G) = 2^d)
    (hℓ : proj.lifts.radical.card = 2^ℓ) (hj : 20 ≤ d+ℓ)
    (hw : MetricWindow P.toLinearMap) :
    Nat.card G = 8192 ∧ ∃ U : Space ≃ₗᵢ[ℝ] Space,
      Carries (U.symm.toContinuousLinearEquiv.trans P) L := by
  obtain ⟨he,_,hg,hs⟩ := finite_quotient_theorem h hm hc hN proj hl hu hd hℓ hj hw
  obtain ⟨U,hU⟩ := identify_grid hg hs
  exact ⟨he,U,identify_transformed h U hU⟩

end
end Leech24.Frame
