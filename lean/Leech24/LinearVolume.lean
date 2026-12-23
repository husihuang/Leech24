import Leech24.OrthantSimplex
import Leech24.BallConstants

/-!
# Volume factors for changes of coordinates
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
open MeasureTheory.Measure

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

def jac (F : E ≃ₗ[ℝ] V) : ℝ :=
  addHaarScalarFactor (volume.map F.symm) volume

omit [FiniteDimensional ℝ E] in
theorem jac_pos (F : E ≃ₗ[ℝ] V) : 0 < jac F := by
  exact_mod_cast (addHaarScalarFactor_pos_of_isAddHaarMeasure (volume.map F.symm) volume)

theorem image_volume (F : E ≃ₗ[ℝ] V) (s : Set E) :
    volume.real (F '' s) = jac F * volume.real s := by
  have hm : MeasurableEmbedding F.symm := F.symm.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have he : F '' s = F.symm ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      simpa using hu
    exact fun h => ⟨F.symm x,h,F.apply_symm_apply x⟩
  rw [he,measureReal_def,← hm.map_apply,
    isAddLeftInvariant_eq_smul (volume.map F.symm) volume,
    smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul]
  rfl

end

theorem simplex_image (F : (ι → ℝ) ≃ₗ[ℝ] V) :
    volume.real (F '' simplex ι) = jac F / (Fintype.card ι).factorial := by
  rw [image_volume,volume_simplex,mul_one_div]

end
end Leech24.Dirichlet
