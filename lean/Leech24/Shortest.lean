import Leech24.StandardRadius

/-!
# The shortest vector and the packing radius of every full lattice
-/
namespace Leech24.Packing
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Voronoi
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {x p : Space} {a r R : ℝ}

def packingRadius (L : Submodule ℤ Space) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ = r} / 2

theorem shortest (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ x ∈ L, x ≠ 0 ∧ ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖ := by
  let s : Set Space := {x ∈ L | x ≠ 0}
  have hs : s.Nonempty := by
    by_contra h
    have he : Submodule.span ℝ (L : Set Space) ≤ ⊥ := by
      exact Submodule.span_le.mpr (fun x hx => by
        show x = 0
        by_contra hn
        exact h ⟨x,hx,hn⟩)
    rw [IsZLattice.span_top] at he
    exact top_ne_bot (le_antisymm he bot_le)
  have hf : FiniteBalls s := fun r =>
    (finite_balls L r).subset (fun _ h => ⟨h.1.1,h.2⟩)
  obtain ⟨x,hx,hm⟩ := hf.exists_min hs
  refine ⟨x,hx.1,hx.2,fun y hy hn => ?_⟩
  have hh : ‖x‖^2 ≤ ‖y‖^2 := hm y ⟨hy,hn⟩
  nlinarith [norm_nonneg y]

theorem packing_spec (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsLeast {r : ℝ | ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ = r} (2 * packingRadius L) := by
  obtain ⟨x,hx,hn,hh⟩ := shortest L
  have hm : IsLeast {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ = r} ‖x‖ := by
    refine ⟨⟨x,hx,hn,rfl⟩,?_⟩
    rintro _ ⟨y,hy,hny,rfl⟩
    exact hh y hy hny
  rw [packingRadius,hm.csInf_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hm

theorem packing_pos (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 < packingRadius L := by
  obtain ⟨x,_,hn,he⟩ := (packing_spec L).1
  linarith only [norm_pos_iff.mpr hn,he]

theorem packing_le (hx : x ∈ L) (hn : x ≠ 0) :
    2 * packingRadius L ≤ ‖x‖ :=
  (packing_spec L).2 ⟨x,hx,hn,rfl⟩

end
end Leech24.Packing
