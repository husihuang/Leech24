import Leech24.StarRegion

/-!
# Volume of the open coefficient simplex
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def orthant (ι : Type*) := {x : ι → ℝ | ∀ i, 0 < x i}
def simplex (ι : Type*) [Fintype ι] := {x : ι → ℝ | x ∈ orthant ι ∧ ∑ i, x i < 1}

omit [Nonempty ι] in
theorem open_orthant (ι : Type*) [Fintype ι] : IsOpen (orthant ι) := by
  rw [orthant,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

omit [Nonempty ι] in
theorem open_simplex (ι : Type*) [Fintype ι] : IsOpen (simplex ι) :=
  (open_orthant ι).inter (isOpen_lt
    (show Continuous (fun x : ι → ℝ => ∑ i, x i) by fun_prop) (continuous_const (y := (1:ℝ))))

omit [Nonempty ι] in
theorem radial_mem (v : Surface ι) {r : ℝ} (hr : 0 < r) :
    r • v.val ∈ orthant ι ↔ v ∈ sector ι := by
  simp only [orthant,sector,mem_setOf_eq,Pi.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left hr]

omit [Nonempty ι] in
theorem finite_simplex (ι : Type*) [Fintype ι] : volume (simplex ι) ≠ ⊤ := by
  have hs : simplex ι ⊆ closedBall (0 : ι → ℝ) 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hx.1 i).le]
    exact (Finset.single_le_sum (f := x) (fun j _ => (hx.1 j).le) (Finset.mem_univ i)).trans hx.2.le
  exact (measure_mono hs).trans_lt measure_closedBall_lt_top |>.ne

theorem simplex_star (ι : Type*) [Fintype ι] [Nonempty ι] : Star (simplex ι) (fun _ => 1) := by
  refine ⟨(open_simplex ι).measurableSet,finite_simplex ι,fun _ _ => one_pos,?_⟩
  intro v r hr
  simp only [simplex,mem_setOf_eq,radial_mem v hr,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact and_congr_right fun hv => (lt_div_iff₀ (total_pos hv)).symm

theorem volume_simplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    volume.real (simplex ι) = 1/(Fintype.card ι).factorial := by
  rw [(simplex_star ι).volume_eq]
  simp

end
end Leech24.Dirichlet
