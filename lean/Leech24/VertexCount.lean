import Leech24.SectionVertex

/-!
# How many lattice points are nearest?

Deleting the zero normal is essential. It accounts for the extra
nearest point in the full-dimensional case, even at a nonsimple vertex.
-/
namespace Leech24.Voronoi
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p y : V} {a : ℝ}

theorem span_card {s : Set V} (hf : s.Finite) (hs : Submodule.span ℝ s = ⊤) :
    finrank ℝ V ≤ s.ncard := by
  letI := hf.fintype
  have hh := finrank_span_le_card (R := ℝ) s
  rw [hs, finrank_top, Set.toFinset_card, ← Nat.card_eq_fintype_card] at hh
  exact hh

theorem span_remove_origin (s : Set V) :
    Submodule.span ℝ (s \ {0}) = Submodule.span ℝ s := by
  rw [← Submodule.span_insert_zero (s := s \ {0}), Set.insert_diff_singleton,
    Submodule.span_insert_zero]

theorem normals_active (hy : y ∈ active L p) :
    normals L y p = Submodule.span ℝ (active L p \ {0}) := by
  rw [normals, Set.insert_eq_of_mem hy, span_remove_origin]

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem vertex_count (hc : CoversSq (L : Set V) 2) (hp : p ∈ vertices L y a) :
    finrank ℝ V ≤ (active L p).ncard := by
  have hf := active_finite hc hp.1.1
  have he : Submodule.span ℝ (insert y (active L p \ {0})) = ⊤ := by
    rw [← Submodule.span_insert_zero, Set.insert_comm, Set.insert_diff_singleton,
      Set.insert_eq_of_mem (active_zero L p)]
    exact hp.2
  exact (span_card (hf.diff.insert _) he).trans
    ((Set.ncard_insert_le _ _).trans_eq (Set.ncard_diff_singleton_add_one (active_zero L p) hf))

theorem full_count (hc : CoversSq (L : Set V) 2) (hp : p ∈ cell L)
    (hs : Submodule.span ℝ (active L p) = ⊤) :
    finrank ℝ V + 1 ≤ (active L p).ncard := by
  have hf := active_finite hc hp
  rw [← Set.ncard_diff_singleton_add_one (active_zero L p) hf]
  exact Nat.add_le_add_right (span_card hf.diff ((span_remove_origin _).trans hs)) _

theorem facet_count (hc : CoversSq (L : Set V) 2) (hp : p ∈ vertices L y a)
    (hy : y ∈ active L p) : finrank ℝ V + 1 ≤ (active L p).ncard := by
  apply full_count hc hp.1.1
  simpa only [normals, Set.insert_eq_of_mem hy] using hp.2

theorem farthest_count (hc : CoversSq (L : Set V) 2) (hp : p ∈ cell L)
    (he : q p = 2) : finrank ℝ V + 1 ≤ (active L p).ncard := by
  apply full_count hc hp
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu
  have hs : p ∈ slice L 0 0 := ⟨hp, by simp⟩
  have hu' : u ∈ (normals L 0 p)ᗮ := by rwa [normals, Submodule.span_insert_zero]
  obtain ⟨t, ht, ha, hb⟩ := move_both hc hs hu'
  by_contra hn
  have hh := q_parallelogram p (t • u)
  rw [q_smul] at hh
  linarith [cell_bound hc ha.1, cell_bound hc hb.1, mul_pos (sq_pos_of_pos ht) (q_pos hn)]

end
end Leech24.Voronoi
