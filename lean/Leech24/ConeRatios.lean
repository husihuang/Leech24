import Leech24.RayScaling
import Leech24.SimplexData

/-!
# The two regular reference factors in (A2)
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

open Angle Vertex

omit [Nonempty ι] in
theorem reprod {s : Finset Node} (e : ι ≃ s) (g : Node → ℝ) :
    ∏ j ∈ s, g j = ∏ i, g (e i) := by
  rw [← Finset.prod_attach s g]
  exact (e.prod_comp (fun i => g i.val)).symm

theorem v_tr : trace (Fin 24) 12 (1/2) 1 1 = cV := by
  norm_num [trace,cV]
  ring

theorem e_tr : trace (Fin 23) (23/2) (2/3) (24/25) (1/2) = cE := by
  norm_num [trace,cE]
  ring

theorem v_regular :
    (C*1*((1/2:ℚ):ℝ))^((12:ℚ):ℝ)*Z (Fin 24) 12 (1/2) = regularV := by
  rw [regularV,show ((12:ℚ):ℝ) = ((12:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num [C]

theorem e_regular :
    (1*(24/25)*((2/3:ℚ):ℝ))^((23/2:ℚ):ℝ)*Z (Fin 23) (23/2) (2/3) = regularE := by
  rw [regularE,show 1*(24/25)*((2/3:ℚ):ℝ) = (4/5:ℝ)^2 by norm_num,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4/5),
    show ((2:ℕ):ℝ)*((23/2:ℚ):ℝ) = ((23:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem regularV_pos : 0 < regularV := lt_trans (by norm_num) regularV_low
theorem regularE_pos : 0 < regularE := lt_trans (by norm_num) regularE_low

theorem v_formula (F : (Fin 24 → ℝ) ≃ₗ[ℝ] V) :
    volume.real (wedge F) = volume.real (F '' simplex (Fin 24)) * regularV *
      ∫ v, (C*q (F (u v)) / den 1 1 v)^(-12:ℝ) ∂refLaw (Fin 24) 12 (1/2) := by
  have h := v_suitable.normalized (by norm_num [C] : 0 < C) (by norm_num) F
  rw [v_regular,show ((12:ℚ):ℝ) = 12 by norm_num] at h
  exact h

theorem e_formula (F : (Fin 23 → ℝ) ≃ₗ[ℝ] V) :
    volume.real (wedge F) = volume.real (F '' simplex (Fin 23)) * regularE *
      ∫ v, (q (F (u v)) / den (24/25) (1/2) v)^(-p) ∂refLaw (Fin 23) (23/2) (2/3) := by
  have h := e_suitable.normalized one_pos (by norm_num) F
  rw [e_regular,show ((23/2:ℚ):ℝ) = p by norm_num [p]] at h
  simpa only [one_mul] using h

end
end Leech24.Dirichlet
