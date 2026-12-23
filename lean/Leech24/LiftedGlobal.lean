import Leech24.LiftedCells

/-!
# A volume average without assumptions on the boundary cones
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Angle Real
variable {w : Node → Space} {i j : Node} {P : Diagram}

open MeasureTheory
variable {L : Submodule ℤ Space} {x : Space} {s : ℝ}

namespace Batch
variable {K : Type*} [Fintype K] [Nonempty K] (C : Batch L K)

theorem log_average (hA : ∀ k, 0 < av (C.A k))
    (hs : ∀ k, 1-12*τ*log fac < τ*log (av (C.A k))+fac^12*ea (C.B k)) :
    C.D*(1-τ*log (1.282678/C.D)-12*τ*log fac) < fac^12*C.weightedB := by
  let t := 1.282678/C.D
  have ht : 0 < t := div_pos (by norm_num) C.D_pos
  have hτ : 0 < τ := by norm_num [τ]
  have hi k : (1-τ*log t+τ-12*τ*log fac) * C.vol k <
      (τ/t)*(C.vol k * av (C.A k)) + fac^12*(C.vol k * ea (C.B k)) := by
    have he := log_le_sub_one_of_pos (div_pos (hA k) ht)
    rw [log_div (hA k).ne' ht.ne'] at he
    have ha := mul_le_mul_of_nonneg_left he hτ.le
    have hb : 1-τ*log t+τ-12*τ*log fac < (τ/t)*av (C.A k) + fac^12*ea (C.B k) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith [hs k]
    linarith only [mul_lt_mul_of_pos_left hb (C.vol_pos k)]
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hi k)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at hh
  have hu : (τ/t)*C.weightedA ≤ τ*C.D := by
    apply le_trans (mul_le_mul_of_nonneg_left C.vertex_bound (div_pos hτ ht).le)
    unfold t
    have := C.D_pos
    exact le_of_eq (by field_simp)
  change C.D*(1-τ*log t-12*τ*log fac) < fac^12*C.weightedB
  unfold D weightedA weightedB at *
  linarith only [hh,hu]


variable [DiscreteTopology L]
variable {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
  {ν : Measure Ω} {η : Measure Ψ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
  {α μ : ℝ} {w : K → Node → Space}

theorem radial (hw : ∀ k, Fits (C.P k) (w k)) (hμ : Vertex.Good μ) (he : EdgeTrace α)
    (ha : ∀ k, (C.P k).vertexCone (w k) ν μ (C.A k))
    (hb : ∀ k, (C.P k).edgeCone (w k) η α (C.B k)) :
    C.D*(1-τ*log (1.282678/C.D)-12*τ*log fac) < 1.001 * edgeTotal L := by
  refine lt_of_lt_of_le (C.log_average (fun k => av_pos fun i => (ha k i).1) ?_) C.edge_bound
  exact fun k => (hw k).angles hμ he (ha k) (hb k)

end Batch

end
end Leech24.Lifted
