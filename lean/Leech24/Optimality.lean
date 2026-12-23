import Leech24.Similarities
import Leech24.Normalized

/-!
# Theorem A. Optimality and uniqueness of the Leech lattice in dimension 24
-/
namespace Leech24.Packing
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Voronoi
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {x p : Space} {a r R : ℝ}

theorem similar_of_ratio (h : ratio L ≤ Real.sqrt 2) : IsLeech L := by
  let a := packingRadius L
  have ha : 0 < a := packing_pos L
  let P := dilate Space a ha.ne'
  let M := ZLattice.comap ℝ L P.toLinearMap
  have hi : ∀ x, x ∈ M ↔ P x ∈ L := fun _ => Iff.rfl
  have hs (x) : ‖P x‖ = a * ‖x‖ := by
    change ‖a • x‖ = _
    rw [norm_smul,Real.norm_of_nonneg ha.le]
  have hm : packingRadius M = 1 := by
    apply mul_left_cancel₀ ha.ne'
    rw [← packing_change ha hi hs,mul_one]
  have he : ratio L = coveringRadius M := by
    rw [ratio,covering_change ha hi hs]
    exact mul_div_cancel_left₀ _ ha.ne'
  rw [he] at h
  have hc : CoversSq (M : Set Space) 2 := covering_sq_le.mp (by
    simpa only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using
      pow_le_pow_left₀ (covering_nonneg M) h 2)
  obtain ⟨U,hu⟩ := uniqueness (unit_min hm) hc
  exact ⟨a,ha,U,hu⟩

/-- Every discrete full-rank lattice in Euclidean 24-space has
covering-to-packing ratio at least √2. Equality characterizes the
Leech lattice up to orthogonal transformations and positive scaling. -/
theorem global_optimality (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    Real.sqrt 2 ≤ ratio L ∧ (ratio L = Real.sqrt 2 ↔ IsLeech L) := by
  have he : ratio L ≤ Real.sqrt 2 → ratio L = Real.sqrt 2 :=
    fun h => ratio_of_similar (similar_of_ratio h)
  constructor
  · exact (le_total (Real.sqrt 2) (ratio L)).elim id (fun h => (he h).ge)
  exact ⟨fun h => similar_of_ratio h.le,ratio_of_similar⟩

/-- A self-contained statement with the ratio and similarity relation expanded. -/
theorem theorem_A (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    Real.sqrt 2 ≤ coveringRadius L / packingRadius L ∧
      (coveringRadius L / packingRadius L = Real.sqrt 2 ↔
        ∃ a : ℝ, 0 < a ∧ ∃ U : Space ≃ₗᵢ[ℝ] Space,
          ∀ x, x ∈ Standard.Λ ↔ a • U x ∈ L) :=
  global_optimality L

end
end Leech24.Packing
