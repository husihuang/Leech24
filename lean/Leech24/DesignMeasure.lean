import Leech24.MinimalMean
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The surface measure and its invariance under orthogonal transformations
-/
namespace Leech24.Design
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Shell Rigidity MeasureTheory
open scoped InnerProductSpace
variable {v w : Space} {f g : Space → ℝ} {n k : ℕ}

abbrev UnitSphere := Metric.sphere (0 : Space) 1
abbrev surface : Measure UnitSphere := (volume : Measure Space).toSphere

def area := surface.real Set.univ

theorem area_pos : 0 < area :=
  ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
    (measure_ne_top _ _)

def rot (U : Space ≃ₗᵢ[ℝ] Space) (z : UnitSphere) : UnitSphere :=
  ⟨U z.val,by
    rw [mem_sphere_zero_iff_norm,U.norm_map]
    exact mem_sphere_zero_iff_norm.mp z.property⟩

theorem rot_measurable (U : Space ≃ₗᵢ[ℝ] Space) : Measurable (rot U) := by
  exact (U.continuous.comp continuous_subtype_val).measurable.subtype_mk

open Set Metric
open scoped Pointwise

theorem preimage_cone (U : Space ≃ₗᵢ[ℝ] Space) (s : Set UnitSphere) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (rot U ⁻¹' s)) =
      U ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨r,hr,_,⟨rot U v,hv,rfl⟩,(map_smul U r v.val).symm⟩
  rintro ⟨r,hr,_,⟨v,hv,rfl⟩,he⟩
  have ht : rot U (rot U.symm v) = v := Subtype.ext (U.apply_symm_apply v.val)
  refine ⟨r,hr,_,⟨rot U.symm v,by rw [mem_preimage,ht];exact hv,rfl⟩,?_⟩
  apply U.injective
  rw [map_smul,← he]
  exact congrArg (fun z : UnitSphere => r • z.val) ht

theorem rotation (U : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (rot U) surface surface := by
  refine ⟨rot_measurable U,?_⟩
  ext s hs
  rw [Measure.map_apply (rot_measurable U) hs,Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((rot_measurable U) hs),preimage_cone,
    U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding]

def integrate (f : Space → ℝ) := ∫ z : UnitSphere, f z.val ∂surface

theorem rotated (U : Space ≃ₗᵢ[ℝ] Space) (hf : Continuous f) :
    integrate (fun x => f (U x)) = integrate f := by
  have he := integral_map (μ := surface) (rot_measurable U).aemeasurable
    ((hf.comp continuous_subtype_val).aestronglyMeasurable
      (μ := Measure.map (rot U) surface))
  rw [(rotation U).map_eq] at he
  exact he.symm

theorem direction_integral (h : ‖v‖ = ‖w‖) (k : ℕ) :
    integrate (fun x => ⟪x,v⟫^k) = integrate (fun x => ⟪x,w⟫^k) := by
  let U : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ (v-w))ᗮ.reflection
  have hu : U v = w := Submodule.reflection_sub h
  have he := rotated U (f := fun x => ⟪x,U v⟫^k) (by fun_prop)
  simp only [U.inner_map_map] at he
  rwa [hu] at he

theorem integrable (hf : Continuous f) :
    Integrable (fun z : UnitSphere => f z.val) surface := by
  haveI : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end
end Leech24.Design
