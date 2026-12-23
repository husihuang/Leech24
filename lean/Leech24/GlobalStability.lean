import Leech24.RelaxedComparison
import Leech24.MarginTransition

/-!
# Global stability and equality in the linear distance bound
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}


open Frame.Shell Extraction

theorem presentation (hm : MinSq (L : Set Space) 4) (hc : nearRange L) : Presented L := by
  have hv : CoversSq (L : Set Space) 2.000001 :=
    covering_sq_le.mp (le_trans hc (by norm_num))
  obtain ⟨P,hp,ht⟩ := Relaxed.Rows.recognition hm hv
  exact presented_of_trace hp (by linarith only [ht]) (Lifted.density hm hv).1

theorem strict_G1 (hm : MinSq (L : Set Space) 4) (hn : ¬ Isometric L) :
    2 + min (1/1000000) (delta L/12) < coveringRadius L^2 :=
  gap_from_presentation hm (presentation hm) hn

theorem eq_G1 (hm : MinSq (L : Set Space) 4) :
    target L ≤ coveringRadius L^2 ∧ (coveringRadius L^2 = target L ↔ Isometric L) := by
  by_cases hi : Isometric L
  · exact ⟨(isometric_eq hi).ge,fun _ => hi,isometric_eq⟩
  have hh := strict_G1 hm hi
  exact ⟨hh.le,fun he => False.elim (hh.ne' he),isometric_eq⟩

theorem near_distance (hm : MinSq (L : Set Space) 4) (hc : nearRange L) :
    delta L ≤ 12*(coveringRadius L^2-2) ∧ 12*(coveringRadius L^2-2) ≤ 0.000012 :=
  near_delta hm hc (presentation hm hc)

theorem near_recovery (hm : MinSq (L : Set Space) 4) (hc : nearRange L) :
    Recovers (shortSet L) L ∧ delta L = recoveredDistance (shortSet L) ∧
      recoveredDistance (shortSet L) ≤ 12*(coveringRadius L^2-2) := by
  obtain ⟨ha,hb⟩ := near_distance hm hc
  exact eq_G8 ha (by linarith only [hb])

theorem near_gap (hm : MinSq (L : Set Space) 4) (hc : nearRange L) :
    (shortSet L).card = 196560 ∧
    (∀ x ∈ shortSet L, 4 ≤ q x ∧ q x ≤ 4+4*(12*(coveringRadius L^2-2))) ∧
    (∀ x ∈ L, x ≠ 0 → x ∉ shortSet L → 6-6*(12*(coveringRadius L^2-2)) ≤ q x) := by
  obtain ⟨ha,hb⟩ := near_distance hm hc
  exact eq_G7 hm ha (by linarith only [hb])

/-- Theorem B, including the equality criterion and the reconstruction clause. -/
theorem theorem_B (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24)))
    [DiscreteTopology L] [IsZLattice ℝ L] (hr : packingRadius L = 1) :
    (2 + min (1/1000000) (delta L/12) ≤ (coveringRadius L / packingRadius L)^2) ∧
    ((coveringRadius L / packingRadius L)^2 = 2 + min (1/1000000) (delta L/12) ↔
      ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ x, x ∈ Standard.Λ ↔ U x ∈ L) ∧
    ((coveringRadius L / packingRadius L)^2 ≤ 2 + 1/1000000 →
      Positive (correction (shortSet L)) ∧
      ∃ U : Space ≃ₗᵢ[ℝ] Space,
        correction (shortSet L) '' (L : Set Space) = U '' (Standard.Λ : Set Space)) := by
  rw [hr,div_one]
  obtain ⟨h₁,h₂⟩ := eq_G1 (unit_min hr)
  exact ⟨h₁,h₂,fun hc => (near_recovery (unit_min hr) hc).1⟩

end
end Leech24.Stability
