import Leech24.AngleCells

/-!
# The weighted fundamental domain bound (2), conditional on the cone and orbit data
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Submodule ℤ E} {u v w : E}

open MeasureTheory Real
namespace Cells
variable {K : Type*} [Fintype K] [Nonempty K] (C : Cells L K)

def slack (k : K) := 0.00982*(C.P k).D + 0.01*(C.P k).Z
def extra := 4096 * ∑ k, C.vol k * C.slack k

omit [Nonempty K] in
theorem extra_nonneg : 0 ≤ C.extra :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
    mul_nonneg (C.vol_pos k).le (add_nonneg
      (mul_nonneg (by norm_num) (C.P k).D_nonneg)
      (mul_nonneg (by norm_num) (C.P k).Z_nonneg)))

theorem log_average (hA : ∀ k, 0 < av (C.A k))
    (hs : ∀ k, 1+C.slack k < τ*log (av (C.A k))+ea (C.B k)) :
    C.D*(1-τ*log (1.282678/C.D)) + C.extra < C.weightedB := by
  let t := 1.282678/C.D
  have ht : 0 < t := div_pos (by norm_num) C.D_pos
  have hτ : 0 < τ := by norm_num [τ]
  have hi k : (1-τ*log t+τ) * C.vol k + C.vol k * C.slack k <
      (τ/t)*(C.vol k * av (C.A k)) + C.vol k * ea (C.B k) := by
    have he := log_le_sub_one_of_pos (div_pos (hA k) ht)
    rw [log_div (hA k).ne' ht.ne'] at he
    have ha := mul_le_mul_of_nonneg_left he hτ.le
    have hb : 1-τ*log t+τ+C.slack k < (τ/t)*av (C.A k) + ea (C.B k) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith [hs k]
    linarith only [mul_lt_mul_of_pos_left hb (C.vol_pos k)]
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hi k)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum] at hh
  have hu : (τ/t)*C.weightedA ≤ τ*C.D := by
    apply le_trans (mul_le_mul_of_nonneg_left C.vertex_bound (div_pos hτ ht).le)
    unfold t
    have := C.D_pos
    exact le_of_eq (by field_simp)
  change C.D*(1-τ*log t) + C.extra < C.weightedB
  unfold D weightedA extra weightedB at *
  linarith only [hh,hu]

variable [FiniteDimensional ℝ E] [DiscreteTopology L]
variable {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
  {ν : Measure Ω} {η : Measure Ψ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
  {α μ : ℝ} {w : K → Node → E}

theorem global_angle (hd : finrank ℝ E = 24) (hm : MinSq (L : Set E) 4) (hc : CoversSq (L : Set E) 2)
    (hw : ∀ k, (C.P k).Realizes (w k)) (hμ : Vertex.Good μ) (he : EdgeTrace α)
    (ha : ∀ k, (C.P k).vertexCone (w k) ν μ (C.A k))
    (hb : ∀ k, (C.P k).edgeCone (w k) η α (C.B k)) :
    C.D*(1-τ*log (1.282678/C.D)) + C.extra < ∑' x : L, radialW (q x.val) := by
  refine lt_of_lt_of_le (C.log_average ?_ ?_) (C.edge_bound hd hm hc)
  · exact fun k => av_pos fun i => (ha k i).1
  · intro k
    rw [slack,← add_assoc]
    exact (hw k).strict_angle hμ he (ha k) (hb k)

theorem equation2_radial (hd : finrank ℝ E = 24) (hm : MinSq (L : Set E) 4) (hc : CoversSq (L : Set E) 2)
    (hw : ∀ k, (C.P k).Realizes (w k)) (hμ : Vertex.Good μ) (he : EdgeTrace α)
    (ha : ∀ k, (C.P k).vertexCone (w k) ν μ (C.A k))
    (hb : ∀ k, (C.P k).edgeCone (w k) η α (C.B k)) :
    C.D*(1-τ*log (1.282678/C.D)) < ∑' x : L, radialW (q x.val) :=
  lt_of_le_of_lt (le_add_of_nonneg_right C.extra_nonneg)
    (C.global_angle hd hm hc hw hμ he ha hb)

end Cells

end
end Leech24.Angle
