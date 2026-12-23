import Leech24.NearDisjointCones
import Leech24.ColumnVolume
import Leech24.AngleCells

/-!
# Relaxed covering bound. The sum of angular masses at a vertex and around each oriented edge
-/
namespace Leech24.Tiling.Near
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

open Dirichlet Metric Filter
open scoped Topology
variable {k m : Orbit L} {a₁ a₂ : Node}

theorem sum_wedges {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (F : ι → Chart n)
    (hd : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ wedge (F i), x ∈ wedge (F j) → i = j) :
    ∑ i ∈ s, volume.real (wedge (F i)) ≤ kappa n := by
  have hp : (↑s : Set ι).PairwiseDisjoint (fun i => wedge (F i)) := by
    intro i hi j hj hne
    exact Set.disjoint_left.mpr fun x hx hy => hne (hd _ hi _ hj x hx hy)
  have hs : (⋃ i ∈ s, wedge (F i)) ⊆ ball (0:Coord n) 1 :=
    iUnion₂_subset fun i _ => inter_subset_right
  rw [← measureReal_biUnion_finset hp (fun i _ => (wedge_open (F i)).measurableSet)
    (fun i _ => measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)]
  have hh := measureReal_mono (μ := volume) hs measure_ball_lt_top.ne
  rwa [kappa_eq,show finrank ℝ (Coord n) = n by simp [Coord]] at hh

variable [DiscreteTopology L]

def vTotal (L : Submodule ℤ Space) [DiscreteTopology L] :=
  ∑ k : Orbit L, ∑ i, volume.real (wedge (VChart k i))

theorem vTotal_pos [Nonempty (Orbit L)] : 0 < vTotal L :=
  Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => wedge_pos _) Finset.univ_nonempty)
    Finset.univ_nonempty

theorem vTotal_le (L : Submodule ℤ Space) [DiscreteTopology L] : vTotal L ≤ kappa 24 := by
  have h := sum_wedges (n := 24) Finset.univ (fun t : Orbit L × Node => VChart t.1 t.2)
    (fun _ _ _ _ _ hx hy => Prod.ext (v_unique hx hy).1 (v_unique hx hy).2)
  rwa [Fintype.sum_prod_type] at h

abbrev Marked (L : Submodule ℤ Space) := Orbit L × Node × Node
def vector (t : Marked L) := direction t.1 t.2.1 t.2.2
def transverse (t : Marked L) := EChart t.1 t.2.1 t.2.2
def eMass (t : Marked L) := volume.real (wedge (transverse t)) / kappa 23

theorem arc_off {t : Marked L} (h : t ∈ arcs (Orbit L)) : t.2.1 ≠ t.2.2 :=
  (Finset.mem_filter.mp h).2

theorem eMass_le (L : Submodule ℤ Space) [DiscreteTopology L] (u : Space) :
    ∑ t ∈ arcs (Orbit L), (if vector t = u then eMass t else 0) ≤ 1 := by
  rw [← Finset.sum_filter]
  unfold eMass
  rw [← Finset.sum_div,div_le_iff₀ (kappa_pos _),one_mul]
  apply sum_wedges (n := 23)
  intro t ht s hs x hx hy
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
  obtain ⟨hs,hf⟩ := Finset.mem_filter.mp hs
  obtain ⟨h₁,h₂,h₃⟩ := e_unique (arc_off ht) (arc_off hs)
    (show direction t.1 t.2.1 t.2.2 = direction s.1 s.2.1 s.2.2 from he.trans hf.symm) hx hy
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

end
end Leech24.Tiling.Near
