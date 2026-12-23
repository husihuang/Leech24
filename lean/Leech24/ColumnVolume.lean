import Leech24.ConeBases

/-!
# Euclidean simplex volume in orthonormal coordinates
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Angle Frame Dirichlet MeasureTheory Set Metric
variable {w : Node → Space} {P : Diagram} {i j : Node}

variable {n : ℕ}
abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Chart (n : ℕ) := (Fin n → ℝ) ≃ₗ[ℝ] Coord n

def rotate (U : Coord n ≃ₗᵢ[ℝ] Coord n) : Coord n ≃ₗ[ℝ] (Fin n → ℝ) :=
  U.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))

def cols (U : Coord n ≃ₗᵢ[ℝ] Coord n) (F : Chart n) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (F.trans (rotate U)).toLinearMap

theorem cols_apply (U : Coord n ≃ₗᵢ[ℝ] Coord n) (F : Chart n) (k l : Fin n) :
    cols U F k l = U (F (fun a => if a = l then 1 else 0)) k := by
  rw [cols,LinearMap.toMatrix'_apply]; rfl

theorem rotate_vol (U : Coord n ≃ₗᵢ[ℝ] Coord n) (s : Set (Coord n)) :
    volume (rotate U '' s) = volume s := by
  have hm : MeasurePreserving (rotate U) volume volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp U.measurePreserving
  have he : MeasurableEmbedding (rotate U) :=
    (rotate U).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [← hm.measure_preimage_emb he,preimage_image_eq _ (rotate U).injective]

theorem cols_volume [NeZero n] (U : Coord n ≃ₗᵢ[ℝ] Coord n) (F : Chart n) :
    volume.real (F '' simplex (Fin n)) = |(cols U F).det| / n.factorial := by
  rw [measureReal_def,← rotate_vol U,image_image]
  change (volume ((F.trans (rotate U)).toLinearMap '' simplex (Fin n))).toReal = _
  rw [Measure.addHaar_image_linearMap,cols,LinearMap.det_toMatrix',ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),← measureReal_def,volume_simplex,Fintype.card_fin,mul_one_div]

end
end Leech24.Tiling
