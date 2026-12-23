import Leech24.DualMinimum

/-!
# Voronoi cells at squared covering bound 2.000001
-/
namespace Leech24.Relaxed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Voronoi Filter Metric Finset
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p u y d w x z : V} {a : ℝ}
def short (L : Submodule ℤ V) := {x ∈ L | q x ≤ 8.000004}

theorem cell_bound (hc : CoversSq (L : Set V) 2.000001) (hp : p ∈ cell L) : q p ≤ 2.000001 := by
  obtain ⟨x, hx, hl⟩ := hc p
  exact (near_iff.mp hp x hx).trans hl

theorem active_short (hc : CoversSq (L : Set V) 2.000001) (hp : p ∈ cell L) :
    active L p ⊆ short L := by
  intro x hx
  have he := (active_iff.mp hx).2
  have hh := q_parallelogram (x-p) p
  rw [sub_add_cancel] at hh
  exact ⟨hx.1, by linarith [q_nonneg (x-p-p), cell_bound hc hp]⟩

theorem long_split (hc : CoversSq (L : Set V) 2.000001) (hx : x ∈ L) (hl : 8.000004 < q x) :
    ∃ v ∈ L, ∃ w ∈ L, x = v + w ∧ q v + q w < q x := by
  obtain ⟨z, hz, ⟨w, hw, he⟩, hq⟩ := parity_representative hc hx
  have ht : x = z + w + w := by rw [show x = (x-z)+z by abel, he]; abel
  have hh := q_parallelogram (z+w) w
  rw [← ht, add_sub_cancel_right] at hh
  exact ⟨z+w, L.add_mem hz hw, w, hw, ht, by linarith⟩

variable [FiniteDimensional ℝ V]

theorem slice_compact (hc : CoversSq (L : Set V) 2.000001) (y : V) (a : ℝ) :
    IsCompact (slice L y a) := by
  have hclosed : IsClosed (slice L y a) := (cell_closed L).inter
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  apply (isCompact_closedBall (0 : V) (Real.sqrt 2.000001)).of_isClosed_subset hclosed
  intro p hp
  rw [mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le (cell_bound hc hp.1)

variable [DiscreteTopology L]

theorem short_finite (L : Submodule ℤ V) [DiscreteTopology L] : (short L).Finite :=
  finite_balls L _

theorem active_finite (hc : CoversSq (L : Set V) 2.000001) (hp : p ∈ cell L) : (active L p).Finite :=
  (short_finite L).subset (active_short hc hp)

theorem short_test (hc : CoversSq (L : Set V) 2.000001)
    (hs : ∀ x ∈ short L, 2 * ⟪p, x⟫ ≤ q x) : p ∈ cell L := by
  by_contra h
  let S := {x ∈ L | q x < 2 * ⟪p, x⟫}
  have hn : S.Nonempty := by
    change ¬ ∀ x ∈ L, 2 * ⟪p, x⟫ ≤ q x at h
    push Not at h
    exact h
  obtain ⟨x, hx, hmin⟩ := ((finite_balls L).subset (show S ⊆ L from fun _ hy => hy.1)).exists_min hn
  have hl : 8.000004 < q x := lt_of_not_ge fun hle => (not_le.mpr hx.2) (hs _ ⟨hx.1, hle⟩)
  obtain ⟨v, hv, w, hw, he, hq⟩ := long_split hc hx.1 hl
  have hh (z : V) (hz : z ∈ L) (hzq : q z < q x) : 2 * ⟪p, z⟫ ≤ q z :=
    le_of_not_gt fun ht => (not_le.mpr hzq) (hmin _ ⟨hz, ht⟩)
  have hv' := hh v hv (by linarith [q_nonneg w])
  have hw' := hh w hw (by linarith [q_nonneg v])
  have ht := hx.2
  rw [he, inner_add_right] at ht
  linarith [show q (v+w) = q x by rw [← he]]


end
end Leech24.Relaxed
