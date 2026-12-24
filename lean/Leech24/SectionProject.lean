import Leech24.SectionMeasure
import Leech24.SignedSection

/-!
# Projection, normalization and injectivity on a fixed section
-/
namespace Leech24.Sections
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Rigidity Finset
open scoped InnerProductSpace
variable {w u v z : Space} {j : ℝ} {k n t : ℕ}

abbrev Chart (w : Space) := (ℝ ∙ w)ᗮ ≃ₗᵢ[ℝ] E

theorem chart_exists (hw : 0 < q w) : Nonempty (Chart w) := by
  have h : w ≠ 0 := by simpa only [Ne,q_eq_zero] using hw.ne'
  haveI : Fact (finrank ℝ Space = 23 + 1) := ⟨by simp [Space,Ax]⟩
  exact ⟨(OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 23 h).repr⟩

def perpendicular (w z : Space) : (ℝ ∙ w)ᗮ :=
  ⟨z - (⟪z,w⟫ / q w) • w,by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq,← q]
    by_cases h : w = 0
    · simp [h]
    rw [div_mul_cancel₀ _ (q_pos h).ne',sub_self]⟩

def radius (w : Space) (j : ℝ) := Real.sqrt (4 - j^2 / q w)

def project (U : Chart w) (j : ℝ) (z : Space) : E :=
  (radius w j)⁻¹ • U (perpendicular w z)

def points (U : Chart w) (j : ℝ) := (cut w j).image (project U j)

theorem project_inj (U : Chart w) (hr : 0 < radius w j) :
    Set.InjOn (project U j) ↑(cut w j) := by
  intro x hx y hy he
  have hp : perpendicular w x = perpendicular w y :=
    U.injective (smul_right_injective E (inv_pos.mpr hr).ne' he)
  have hh := congrArg (fun a : (ℝ ∙ w)ᗮ => (a : Space)) hp
  change x - (⟪x,w⟫ / q w) • w = y - (⟪y,w⟫ / q w) • w at hh
  rw [(mem_cut.mp hx).2,(mem_cut.mp hy).2] at hh
  simpa only [sub_add_cancel] using congrArg (· + (j/q w) • w) hh

theorem perpendicular_q (hw : 0 < q w) (hz : z ∈ cut w j) :
    q (perpendicular w z) = 4 - j^2 / q w := by
  obtain ⟨hm,he⟩ := mem_cut.mp hz
  change q (z - (⟪z,w⟫ / q w) • w) = _
  rw [q_sub,q_smul,real_inner_smul_right,he,(mem_sphere.mp hm).2]
  field_simp
  ring

theorem point_unit (U : Chart w) (hw : 0 < q w) (hr : 0 < radius w j) :
    ∀ x ∈ points U j, ‖x‖ = 1 := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have he : ‖perpendicular w z‖ = radius w j := by
    rw [radius,← perpendicular_q hw hz,q,Real.sqrt_sq (norm_nonneg _)]
  rw [project,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,U.norm_map,he,
    inv_mul_cancel₀ hr.ne']

end
end Leech24.Sections
