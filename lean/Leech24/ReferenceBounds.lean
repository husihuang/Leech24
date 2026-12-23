import Leech24.NormalizedIntegral
import Leech24.Reference0
import Leech24.Reference1
import Leech24.Reference2
import Leech24.Reference3

/-!
# The two regular cone integrals and the trace constants
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real MeasureTheory Set
variable {x y : ℝ} {p b : ℚ} {n : ℕ}
theorem Z0 :
    16476662129/10^7 ≤ Z (Fin 24) (12) (1/2) ∧ Z (Fin 24) (12) (1/2) ≤ 16476662130/10^7 := by
  have hh := Z_bounds (Fin 24) (by decide +kernel : permitted (12) 66) (by decide +kernel : Range (1/2))
  rw [Fintype.card_fin] at hh
  constructor
  · apply le_trans _ hh.1
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr bound0.1
  apply hh.2.trans
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr bound0.2

theorem Z1 :
    30575380678/10^7 ≤ Z (Fin 24) (13) (1/2) ∧ Z (Fin 24) (13) (1/2) ≤ 30575380679/10^7 := by
  have hh := Z_bounds (Fin 24) (by decide +kernel : permitted (13) 66) (by decide +kernel : Range (1/2))
  rw [Fintype.card_fin] at hh
  constructor
  · apply le_trans _ hh.1
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr bound1.1
  apply hh.2.trans
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr bound1.2

theorem Z2 :
    544022616998/10^7 ≤ Z (Fin 23) (23/2) (2/3) ∧ Z (Fin 23) (23/2) (2/3) ≤ 544022616999/10^7 := by
  have hh := Z_bounds (Fin 23) (by decide +kernel : permitted (23/2) 106) (by decide +kernel : Range (2/3))
  rw [Fintype.card_fin] at hh
  constructor
  · apply le_trans _ hh.1
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr bound2.1
  apply hh.2.trans
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr bound2.2

theorem Z3 :
    1408718245653/10^7 ≤ Z (Fin 23) (25/2) (2/3) ∧ Z (Fin 23) (25/2) (2/3) ≤ 1408718245660/10^7 := by
  have hh := Z_bounds (Fin 23) (by decide +kernel : permitted (25/2) 106) (by decide +kernel : Range (2/3))
  rw [Fintype.card_fin] at hh
  constructor
  · apply le_trans _ hh.1
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr bound3.1
  apply hh.2.trans
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr bound3.2

open Angle

def cV := 1 - Z (Fin 24) 13 (1/2)/(2 * Z (Fin 24) 12 (1/2))
def cE := (24/25)*(1 - Z (Fin 23) (25/2) (2/3)/(3 * Z (Fin 23) (23/2) (2/3)))

theorem v_pos : 0 < Z (Fin 24) 12 (1/2) := lt_of_lt_of_le (by norm_num) Z0.1
theorem e_pos : 0 < Z (Fin 23) (23/2) (2/3) := lt_of_lt_of_le (by norm_num) Z2.1

theorem v_trace : Vertex.Good cV := by
  have hp := v_pos
  unfold Vertex.Good cV
  constructor <;> field_simp <;> linarith only [Z0.1,Z0.2,Z1.1,Z1.2]

theorem e_trace : EdgeTrace cE := by
  have hp := e_pos
  unfold EdgeTrace cE
  constructor <;> field_simp <;> linarith only [Z2.1,Z2.2,Z3.1,Z3.2]

def regularV := (12/25:ℝ)^12 * Z (Fin 24) 12 (1/2)
def regularE := (4/5:ℝ)^23 * Z (Fin 23) (23/2) (2/3)

theorem regularV_low : 0.24647001 < regularV := by
  unfold regularV
  linarith only [Z0.1]

theorem regularE_low : 321.1342 < regularE := by
  unfold regularE
  linarith only [Z2.1]

end
end Leech24.Dirichlet
