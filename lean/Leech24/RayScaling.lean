import Leech24.WedgeNormalized

/-!
# Independent positive rescalings of all cone generators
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

omit [Fintype ι] [Nonempty ι] in
def scale (d : ι → ℝ) (h : ∀ i, 0 < d i) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun x i := d i * x i
  invFun x i := x i / d i
  left_inv _ := funext fun i => mul_div_cancel_left₀ _ (h i).ne'
  right_inv _ := funext fun i => mul_div_cancel₀ _ (h i).ne'
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

variable (d : ι → ℝ) (h : ∀ i, 0 < d i) (F : (ι → ℝ) ≃ₗ[ℝ] V)

omit [Nonempty ι] [Fintype ι] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem scaled_wedge : wedge ((scale d h).trans F) = wedge F := by
  have he : scale d h '' orthant ι = orthant ι := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      exact mul_pos (h i) (hy i)
    exact fun hx => ⟨(scale d h).symm x,fun i => div_pos (hx i) (h i),LinearEquiv.apply_symm_apply _ _⟩
  unfold wedge
  rw [show ⇑((scale d h).trans F) = fun x => F (scale d h x) from rfl,← image_image F (scale d h),he]

omit [Nonempty ι] in
theorem scale_det : LinearMap.det (scale d h).toLinearMap = ∏ i, d i := by
  have he : LinearMap.toMatrix' (scale d h).toLinearMap = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix'_apply,Matrix.diagonal_apply]
    change d i * (if i = j then 1 else 0) = _
    split <;> simp
  rw [← LinearMap.det_toMatrix',he,Matrix.det_diagonal]

omit [Nonempty ι] in
theorem scaled_image :
    volume.real (((scale d h).trans F) '' simplex ι) =
      (∏ i, d i) * volume.real (F '' simplex ι) := by
  have hp := Finset.prod_pos (s := Finset.univ) fun i _ => h i
  rw [show ⇑((scale d h).trans F) = fun x => F (scale d h x) from rfl,← image_image F (scale d h),image_volume,image_volume]
  change jac F * (volume ((scale d h).toLinearMap '' simplex ι)).toReal = _
  rw [Measure.addHaar_image_linearMap,scale_det,abs_of_pos hp,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le,measureReal_def]
  ring

omit [Nonempty ι] in
theorem wedge_pos : 0 < volume.real (wedge F) := by
  let a := (1 : ι → ℝ)
  let t := 1/(‖F a‖+1)
  have ht : 0 < t := by unfold t; positivity
  have hn : (wedge F).Nonempty := by
    refine ⟨F (t • a),⟨t • a,fun i => mul_pos ht one_pos,rfl⟩,?_⟩
    rw [mem_ball_zero_iff,map_smul,norm_smul,Real.norm_of_nonneg ht.le]
    unfold t
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  refine ENNReal.toReal_pos ((wedge_open F).measure_pos volume hn).ne' ?_
  exact measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne

end
end Leech24.Dirichlet
