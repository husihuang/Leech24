import Leech24.RelaxedVertices

/-!
# Active constraints and the overlap of two maximizing faces
-/
namespace Leech24.Relaxed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Voronoi Filter Metric Finset
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p u y d w x z : V} {a : ℝ}
variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem vertex_count (hc : CoversSq (L : Set V) 2.000001) (hp : p ∈ vertices L y a) :
    finrank ℝ V ≤ (active L p).ncard := by
  have hf := active_finite hc hp.1.1
  have he : Submodule.span ℝ (insert y (active L p \ {0})) = ⊤ := by
    rw [← Submodule.span_insert_zero, Set.insert_comm, Set.insert_diff_singleton,
      Set.insert_eq_of_mem (active_zero L p)]
    exact hp.2
  exact (span_card (hf.diff.insert _) he).trans
    ((Set.ncard_insert_le _ _).trans_eq (Set.ncard_diff_singleton_add_one (active_zero L p) hf))

theorem full_count (hc : CoversSq (L : Set V) 2.000001) (hp : p ∈ cell L)
    (hs : Submodule.span ℝ (active L p) = ⊤) :
    finrank ℝ V + 1 ≤ (active L p).ncard := by
  have hf := active_finite hc hp
  rw [← Set.ncard_diff_singleton_add_one (active_zero L p) hf]
  exact Nat.add_le_add_right (span_card hf.diff ((span_remove_origin _).trans hs)) _

theorem facet_count (hc : CoversSq (L : Set V) 2.000001) (hp : p ∈ vertices L y a)
    (hy : y ∈ active L p) : finrank ℝ V + 1 ≤ (active L p).ncard := by
  apply full_count hc hp.1.1
  simpa only [normals, Set.insert_eq_of_mem hy] using hp.2

theorem common_count (hc : CoversSq (L : Set V) 2.000001) (hw : w ∈ L)
    (hp : p ∈ face L w) (hz : z ∈ face L w)
    (h₁ : maximizes (face L w) d p) (h₂ : maximizes (face L w) d z)
    (hd : ∀ s ⊆ short L, s.ncard ≤ 22 → d ∉ Submodule.span ℝ s) :
    24 ≤ (active L p ∩ active L z).ncard := by
  have hm := mid_face hp hz
  have hu := max_normal hc hm (mid_max h₁ h₂)
  rw [normals_active (face_active hw hm)] at hu
  have hn : 22 < (active L (mid p z) \ {0}).ncard :=
    lt_of_not_ge fun hle => hd _ (fun _ hx => active_short hc hm.1 hx.1) hle hu
  have hf := active_finite hc hm.1
  refine le_trans ?_ (Set.ncard_le_ncard (mid_active hp.1 hz.1)
    ((active_finite hc hp.1).inter_of_left _))
  rw [← Set.ncard_diff_singleton_add_one (active_zero _ _) hf]
  omega


end
end Leech24.Relaxed
