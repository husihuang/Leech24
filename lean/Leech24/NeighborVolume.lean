import Leech24.NeighborIndex

/-!
# Unimodularity of the cyclic neighbor
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {L : Submodule ℤ Space} {n : ℕ} {c x y z : Space} {k j : ℤ}
variable {C : BCode} {h : Golay C} {u : Space}

theorem Primitive.discrete (e : Primitive h.lattice c n) :
    DiscreteTopology (neighbor h.lattice c) :=
  discrete_of_min _ (show (0:ℝ) < 2 by norm_num) (even_minimum e.neighbor_even)

theorem Primitive.full (e : Primitive h.lattice c n) [DiscreteTopology (neighbor h.lattice c)] :
    IsZLattice ℝ (neighbor h.lattice c) := by
  constructor
  apply top_unique
  rw [← e.common_span]
  exact Submodule.span_mono (common_neighbor _ _)

theorem Primitive.volume (e : Primitive h.lattice c n) [DiscreteTopology (neighbor h.lattice c)]
    [IsZLattice ℝ (neighbor h.lattice c)] : ZLattice.covolume (neighbor h.lattice c) = 1 := by
  letI : DiscreteTopology (common h.lattice c) := DiscreteTopology.of_subset
    (s := (h.lattice : Set Space)) (t := (common h.lattice c : Set Space))
      h.discrete_scaled (common_le _ _)
  letI : IsZLattice ℝ (common h.lattice c) := ⟨e.common_span⟩
  have h₁ := ZLattice.covolume_div_covolume_eq_relIndex' (common h.lattice c) _ (common_le _ _)
  have h₂ := ZLattice.covolume_div_covolume_eq_relIndex' (common h.lattice c) _ (common_neighbor _ _)
  rw [h.covolume,div_one,e.common_index] at h₁
  rw [h₁,e.neighbor_index,div_eq_iff (ZLattice.covolume_pos _ MeasureTheory.volume).ne'] at h₂
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast e.pos.ne')
  rw [mul_one]
  exact h₂.symm

structure Unimodular (L : Submodule ℤ Space) : Prop where
  discrete : DiscreteTopology L
  full : @IsZLattice ℝ _ Space _ _ L discrete
  even : EvenSq (L : Set Space)
  volume : ZLattice.covolume L = 1

theorem Primitive.unimodular (e : Primitive h.lattice c n) :
    Unimodular (neighbor h.lattice c) := by
  letI := e.discrete
  letI := e.full
  exact ⟨inferInstance,inferInstance,e.neighbor_even,e.volume⟩

end
end Leech24.Cover
