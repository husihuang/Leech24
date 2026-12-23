import Leech24.Attainment

/-!
# Zero distance and the upper estimate complementary to (G1)
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

def Isometric (L : Submodule ℤ Space) :=
  ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ x, x ∈ Standard.Λ ↔ U x ∈ L

theorem delta_zero : delta L = 0 ↔ Isometric L := by
  constructor
  · intro h
    obtain ⟨P,hp,he⟩ := minimizer_exists L
    have ht := (distortion_zero P).mp (he.trans h)
    have hi (x) : ‖P.toLinearEquiv x‖ = ‖x‖ := by
      change ‖P x‖ = ‖x‖
      have hx := ht x
      unfold q at hx
      nlinarith [norm_nonneg (P x),norm_nonneg x]
    exact ⟨⟨P.toLinearEquiv,hi⟩,hp⟩
  rintro ⟨U,h⟩
  have hu : Carries U.toContinuousLinearEquiv L := h
  have he : distortion U.toContinuousLinearEquiv = 0 :=
    (distortion_zero _).mpr (Symmetry.iso_q U)
  exact le_antisymm ((delta_le hu).trans he.le) (delta_nonneg _)

theorem isometric_radii (h : Isometric L) :
    packingRadius L = 1 ∧ coveringRadius L = sqrt 2 := by
  obtain ⟨U,hu⟩ := h
  have hi : Carries U.toContinuousLinearEquiv L := hu
  have he (x) : ‖U.toContinuousLinearEquiv x‖ = (1:ℝ) * ‖x‖ := by rw [one_mul]; exact U.norm_map _
  simp only [packing_change one_pos hi he,covering_change one_pos hi he,one_mul,
    standard_radii.1,standard_radii.2,and_self]

theorem covering_upper (hp : Carries P L) :
    coveringRadius L^2 ≤ 2 * (1 + distortion P) := by
  apply covering_sq_le.mpr
  intro y
  obtain ⟨x,rfl⟩ := P.surjective y
  obtain ⟨v,hv,he⟩ := standard_covers x
  refine ⟨P v,(hp v).mp hv,?_⟩
  rw [← map_sub,mul_comm]
  exact (distortion_bounds (le_refl (distortion P)) _).2.trans
    (mul_le_mul_of_nonneg_left he (by linarith only [distortion_nonneg P]))

theorem delta_upper (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    coveringRadius L^2 - 2 ≤ 2 * delta L := by
  obtain ⟨P,hp,he⟩ := minimizer_exists L
  rw [← he]
  linarith only [covering_upper hp]

end
end Leech24.Stability
