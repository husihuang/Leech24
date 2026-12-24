import Leech24.SectionProject
import Leech24.SectionPower
import Leech24.CutFourDesign

/-!
# Transport of the directional powers to the projected points
-/
namespace Leech24.Sections
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Rigidity Finset
open scoped InnerProductSpace
variable {w u v z : Space} {j : ℝ} {k n t : ℕ}

def axis (U : Chart w) (x : E) : Space := U.symm x

theorem axis_orthogonal (U : Chart w) (x : E) : ⟪axis U x,w⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp (U.symm x).property

theorem axis_norm (U : Chart w) (x : E) : ‖axis U x‖ = ‖x‖ :=
  U.symm.norm_map x

theorem project_dot (U : Chart w) (j : ℝ) (z : Space) (x : E) :
    ⟪project U j z,x⟫ = (radius w j)⁻¹ * ⟪z,axis U x⟫ := by
  rw [project,real_inner_smul_left,← U.symm.inner_map_map,U.symm_apply_apply]
  change _ * ⟪z - (⟪z,w⟫ / q w) • w,axis U x⟫ = _
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm (axis U x) w,
    axis_orthogonal,mul_zero,sub_zero]

theorem point_power (U : Chart w) (hr : 0 < radius w j) (x : E) (k : ℕ) :
    (∑ z ∈ points U j, ⟪z,x⟫^k) = ((radius w j)⁻¹)^k * moment w j (axis U x) k := by
  rw [points,sum_image (project_inj U hr),moment,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [project_dot,mul_pow]

theorem point_uniform (U : Chart w) (hr : 0 < radius w j) (hh : EqualPowers w j t) :
    Uniform (points U j) t := by
  intro k hk x y he
  rw [point_power U hr,point_power U hr,
    hh k hk (axis U x) (axis U y) (axis_orthogonal U x) (axis_orthogonal U y)
      (by simp only [q,axis_norm,he])]

end
end Leech24.Sections
