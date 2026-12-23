import Leech24.Farthest

/-!
# Equivalent radius tests, including the endpoints
-/
namespace Leech24.Packing
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Voronoi
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {x p : Space} {a r R : ℝ}

theorem packing_ge : r ≤ packingRadius L ↔ ∀ x ∈ L, x ≠ 0 → 2*r ≤ ‖x‖ := by
  constructor
  · exact fun h _ hx hn => le_trans (by linarith only [h]) (packing_le hx hn)
  intro h
  obtain ⟨x,hx,hn,he⟩ := (packing_spec L).1
  linarith only [h x hx hn,he]

theorem covering_le : coveringRadius L ≤ R ↔ ∀ p : Space, ∃ x ∈ L, ‖p-x‖ ≤ R := by
  constructor
  · intro h p
    obtain ⟨x,hx,he⟩ := (nearest_spec L p).1
    exact ⟨x,hx,he.le.trans (((covering_spec L).2 ⟨p,rfl⟩).trans h)⟩
  intro h
  obtain ⟨p,hp⟩ := (covering_spec L).1
  obtain ⟨x,hx,he⟩ := h p
  rw [← hp]
  exact le_trans ((nearest_spec L p).2 ⟨x,hx,rfl⟩) he

theorem covering_nonneg (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 ≤ coveringRadius L := by
  obtain ⟨x,_,he⟩ := (covering_le.mp (le_refl (coveringRadius L))) 0
  exact le_trans (norm_nonneg _) he

theorem covering_sq_le : coveringRadius L ^ 2 ≤ R ↔ CoversSq (L : Set Space) R := by
  constructor
  · intro h p
    obtain ⟨x,hx,he⟩ := (covering_le.mp (le_refl (coveringRadius L))) p
    exact ⟨x,hx,le_trans (pow_le_pow_left₀ (norm_nonneg _) he 2) h⟩
  intro h
  obtain ⟨p,hp⟩ := (covering_spec L).1
  obtain ⟨x,hx,he⟩ := h p
  have hh : coveringRadius L ≤ ‖p-x‖ := hp ▸ ((nearest_spec L p).2 ⟨x,hx,rfl⟩ : _ ≤ ‖p-x‖)
  exact le_trans (pow_le_pow_left₀ (covering_nonneg L) hh 2) he

theorem unit_min (hr : packingRadius L = 1) : MinSq (L : Set Space) 4 := by
  intro x hx hn
  have he := packing_le hx hn
  unfold q
  nlinarith only [he,hr]

theorem standard_radii : packingRadius Standard.Λ = 1 ∧
    coveringRadius Standard.Λ = Real.sqrt 2 := by
  constructor
  · exact le_antisymm (Standard.packing_radius.2 (packing_ge.mp le_rfl))
      (packing_ge.mpr Standard.packing_radius.1)
  exact le_antisymm (covering_le.mpr Standard.covering_radius.1)
    (Standard.covering_radius.2 (covering_le.mp le_rfl))

end
end Leech24.Packing
