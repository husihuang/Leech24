import Leech24.Shortest

/-!
# Attainment of the max–min in the definition of covering radius
-/
namespace Leech24.Packing
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Voronoi
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {x p : Space} {a r R : ℝ}

def nearestDistance (L : Submodule ℤ Space) (p : Space) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ L, ‖p-x‖ = r}

def coveringRadius (L : Submodule ℤ Space) : ℝ :=
  sSup (Set.range (nearestDistance L))

def ratio (L : Submodule ℤ Space) := coveringRadius L / packingRadius L

omit [IsZLattice ℝ L] in
theorem nearest_spec (L : Submodule ℤ Space) [DiscreteTopology L] (p : Space) :
    IsLeast {r : ℝ | ∃ x ∈ L, ‖p-x‖ = r} (nearestDistance L p) := by
  obtain ⟨x,hx,hp⟩ := Voronoi.nearest L p
  have hh : IsLeast {r : ℝ | ∃ y ∈ L, ‖p-y‖ = r} ‖p-x‖ := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have ht := near_iff.mp hp _ (L.sub_mem hy hx)
    rw [sub_sub_sub_cancel_right] at ht
    unfold q at ht
    nlinarith [norm_nonneg (p-y)]
  rw [nearestDistance,hh.csInf_eq]
  exact hh

theorem compact_cell (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsCompact (cell L) := by
  let b := Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ
  refine (isCompact_closedBall (0 : Space) (∑ i, ‖B i‖)).of_isClosed_subset (cell_closed _) ?_
  intro p hp
  have hx : (ZSpan.floor B p : Space) ∈ L := by
    exact (le_of_eq (b.ofZLatticeBasis_span ℝ)) (ZSpan.floor B p).property
  have ht : ‖p‖^2 ≤ ‖ZSpan.fract B p‖^2 := near_iff.mp hp _ hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_trans (by nlinarith [norm_nonneg (ZSpan.fract B p)]) (ZSpan.norm_fract_le B p)

theorem covering_spec (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsGreatest (Set.range (nearestDistance L)) (coveringRadius L) := by
  have hz : (0:Space) ∈ cell L := by
    intro x _
    rw [inner_zero_left,mul_zero]
    exact q_nonneg x
  obtain ⟨p,hp,hm⟩ := (compact_cell L).exists_isMaxOn ⟨0,hz⟩ continuous_norm.continuousOn
  have hh : IsGreatest (Set.range (nearestDistance L)) ‖p‖ := by
    constructor
    · obtain ⟨x,hx,he⟩ := (nearest_spec L p).1
      refine ⟨p,le_antisymm ((nearest_spec L p).2 ⟨0,L.zero_mem,by rw [sub_zero]⟩) ?_⟩
      rw [← he]
      have ht := near_iff.mp hp x hx
      unfold q at ht
      nlinarith [norm_nonneg (p-x)]
    rintro _ ⟨z,rfl⟩
    obtain ⟨v,hv,hzv⟩ := Voronoi.nearest L z
    exact le_trans ((nearest_spec L z).2 ⟨v,hv,rfl⟩) (hm hzv)
  rw [coveringRadius,hh.csSup_eq]
  exact hh

end
end Leech24.Packing
