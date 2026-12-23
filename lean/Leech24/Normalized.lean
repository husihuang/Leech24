import Leech24.EquationC7
import Leech24.StandardRadius

/-!
# The normalized packing and covering theorem in dimension 24
-/
namespace Leech24.Packing
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard

/-- Any full lattice with minimum at least two and covering radius
at most √2 is an orthogonal image of the polynomial Leech lattice. -/
theorem uniqueness {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ x, x ∈ Standard.Λ ↔ U x ∈ L :=
  Symmetry.isometry_of_averages Symmetry.equation_C7 hm hc

/-- The normalized constraints characterize the entire isometry orbit. -/
theorem normalized (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    MinSq (L : Set Space) 4 ∧ CoversSq (L : Set Space) 2 ↔
    ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ x, x ∈ Standard.Λ ↔ U x ∈ L := by
  constructor
  · exact fun h => uniqueness h.1 h.2
  rintro ⟨U,hu⟩
  constructor
  · intro x hx hn
    obtain ⟨y,rfl⟩ := U.surjective x
    have he := standard_min _ ((hu _).mpr hx) (fun h => hn (by rw [h,map_zero]))
    simpa only [q,U.norm_map] using he
  intro p
  obtain ⟨z,rfl⟩ := U.surjective p
  obtain ⟨x,hx,hq⟩ := standard_covers z
  exact ⟨U x,(hu x).mp hx,by rw [← map_sub,q,U.norm_map]; exact hq⟩

end
end Leech24.Packing
