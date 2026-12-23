import Leech24.Geometry
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The open cone of right-hand sides of strict inequalities
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)} {b : ι → ℝ}

def feasible (A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) : Set (ι → ℝ) :=
  {x | ∃ w, (∀ i, 0 ≤ w i) ∧ ∀ i, A w i < x i}

omit [Fintype ι] [Fintype κ] in
theorem cone_convex (A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) : Convex ℝ (feasible A) := by
  rintro x ⟨u,hu,he⟩ y ⟨v,hv,hf⟩ a c ha hc hac
  refine ⟨a • u + c • v,fun i => add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hc (hv i)),?_⟩
  intro i
  rw [map_add,map_smul,map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases ha.eq_or_lt with hz|hz
  · have hp : 0 < c := by linarith
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (he i).le ha)
      (mul_lt_mul_of_pos_left (hf i) hp)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (he i) hz)
    (mul_le_mul_of_nonneg_left (hf i).le hc)

omit [Fintype κ] in
theorem cone_open (A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) : IsOpen (feasible A) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro x ⟨w,hw,hh⟩
  refine ⟨⋂ i, {z : ι → ℝ | A w i < z i},?_,?_,Set.mem_iInter.mpr hh⟩
  · exact fun z hz => ⟨w,hw,Set.mem_iInter.mp hz⟩
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))

omit [Fintype ι] [Fintype κ] in
theorem cone_ones (A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) {t : ℝ} (ht : 0 < t) :
    t • (1 : ι → ℝ) ∈ feasible A := by
  exact ⟨0,fun _ => le_rfl,fun i => by simp [ht]⟩

omit [Fintype ι] [Fintype κ] in
theorem cone_shift {x : ι → ℝ} {w : κ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, A w i ≤ x i) : t • x + 1 ∈ feasible A := by
  refine ⟨t • w,fun i => mul_nonneg ht (hw i),fun i => ?_⟩
  rw [map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
  linarith only [mul_le_mul_of_nonneg_left (ha i) ht]

end
end Leech24.Cycles
