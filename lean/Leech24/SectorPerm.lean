import Leech24.BarycentricLaw

/-!
# Reindexing a direction on the coordinate sphere
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι]

def permute (e : Equiv.Perm ι) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm

omit [Fintype ι] in
theorem permute_apply (e : Equiv.Perm ι) (x : ι → ℝ) (i : ι) : permute e x i = x (e i) := by
  rw [permute,MeasurableEquiv.coe_piCongrLeft]
  simpa using Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e.symm x (e i)

theorem permute_norm (e : Equiv.Perm ι) (x : ι → ℝ) : ‖permute e x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
    rw [permute_apply]
    exact norm_le_pi_norm _ _
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  simpa only [permute_apply,Equiv.apply_symm_apply] using norm_le_pi_norm (permute e x) (e.symm i)

def turn (e : Equiv.Perm ι) (v : Surface ι) : Surface ι :=
  ⟨permute e v.val,by rw [mem_sphere_zero_iff_norm,permute_norm]; exact mem_sphere_zero_iff_norm.mp v.property⟩

theorem turn_apply (e : Equiv.Perm ι) (v : Surface ι) (i : ι) :
    (turn e v).val i = v.val (e i) := permute_apply _ _ _

theorem turn_measurable (e : Equiv.Perm ι) : Measurable (turn e) :=
  ((permute e).measurable.comp measurable_subtype_coe).subtype_mk

def turns (e : Equiv.Perm ι) : Surface ι ≃ᵐ Surface ι where
  toFun := turn e
  invFun := turn e.symm
  left_inv := fun v => Subtype.ext (funext fun i => by simp [turn_apply])
  right_inv := fun v => Subtype.ext (funext fun i => by simp [turn_apply])
  measurable_toFun := turn_measurable e
  measurable_invFun := turn_measurable e.symm

theorem turn_total (e : Equiv.Perm ι) (v : Surface ι) :
    total (turn e v) = total v := by
  simp only [total,turn_apply]
  exact Equiv.sum_comp e v.val

theorem turn_u (e : Equiv.Perm ι) (v : Surface ι) (i : ι) :
    u (turn e v) i = u v (e i) := by simp only [u,turn_total,turn_apply]

theorem turn_stat (e : Equiv.Perm ι) (v : Surface ι) :
    statistic (turn e v) = statistic v := by
  simp only [statistic,squares,turn_u]
  exact Equiv.sum_comp e (fun i => u v i ^ 2)

end
end Leech24.Dirichlet
