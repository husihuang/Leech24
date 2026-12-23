import Leech24.PriorityRank
import Leech24.OpenHull

/-!
# Away from the null union of proper affine spans
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Set Metric Filter
open scoped Topology
variable {L : Submodule ℤ Space} {x c z v : Space} {t : ℝ}

variable {ι : Type*} [Fintype ι] {f : ι → Space} {u : ι → ℝ}

open MeasureTheory

def general (L : Submodule ℤ Space) (x : Space) :=
  ∀ n : ℕ, ∀ g : Fin n → L, x ∈ affineSpan ℝ (range (fun i => (g i).val)) →
    affineSpan ℝ (range (fun i => (g i).val)) = ⊤

theorem countable_lattice (L : Submodule ℤ Space) [DiscreteTopology L] : Countable L := by
  have hh := Set.countable_iUnion (fun n : ℕ => (finite_balls L n).countable)
  refine Set.countable_coe_iff.mpr (hh.mono ?_)
  intro z hz
  obtain ⟨n,hn⟩ := exists_nat_gt (q z)
  exact mem_iUnion.mpr ⟨n,hz,hn.le⟩

theorem ae_general (L : Submodule ℤ Space) [DiscreteTopology L] :
    ∀ᵐ x ∂volume, general L x := by
  haveI : Countable L := countable_lattice L
  unfold general
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun g => ?_
  let A := affineSpan ℝ (range (fun i => (g i).val))
  by_cases h : A = ⊤
  · exact Eventually.of_forall fun _ _ => h
  have he : ∀ᵐ x : Space ∂volume, x ∉ A := by
    rw [ae_iff]
    simpa using Measure.addHaar_affineSubspace volume A h
  exact he.mono fun _ hn h' => False.elim (hn h')

theorem general.full (hg : general L x) (hf : ∀ i, f i ∈ L)
    (hx : x ∈ convexHull ℝ (range f)) : vectorSpan ℝ (range f) = ⊤ := by
  let e := (Fintype.equivFin ι).symm
  let g := fun i => (⟨f (e i),hf _⟩ : L)
  have hr : range (fun i => (g i).val) = range f := e.surjective.range_comp f
  have ha := hg _ g
  rw [hr] at ha
  rw [← direction_affineSpan,ha (convexHull_subset_affineSpan _ hx),AffineSubspace.direction_top]

theorem Priority.sum_one (h : Priority f x u) : ∑ i : used u, u i.val = 1 := by
  simpa using (h.remove (fun _ => (1:ℝ))).trans
    (by simpa using (show ∑ i, u i = 1 from h.valid.1.2) : (∑ i, u i • (1:ℝ)) = 1)

theorem Priority.card (h : Priority f x u) (hg : general L x) (hf : ∀ i, f i ∈ L) :
    Fintype.card (used u) = 25 := by
  let g := fun i : used u => f i.val
  have hx : x ∈ convexHull ℝ (range g) := by
    rw [← (show ∑ i : used u, u i.val • g i = x from (h.remove f).trans h.valid.2)]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => i.property.le) h.sum_one
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  haveI : Nonempty (used u) := by
    by_contra! he
    have hh := h.sum_one
    simp at hh
  have ha : AffineIndependent ℝ g := h.independent
  rw [← ha.finrank_vectorSpan_add_one,hg.full (fun _ => hf _) hx]
  simp [Space,Ax]

end
end Leech24.Tiling
