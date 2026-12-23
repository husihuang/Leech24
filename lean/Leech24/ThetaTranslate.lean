import Leech24.ThetaShift

/-!
# Transport of the normalized comparison between parameters
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

variable {D : Submodule ℤ Space} [DiscreteTopology D] [IsZLattice ℝ D]
  {j : ℕ} {ρ : ℝ} {R : Recipe}

open Short

def factor (j : ℕ) : ℚ := multiplier j / (85/100)

theorem factor_pos (j : ℕ) : 0 < (factor j:ℝ) := by
  simp only [factor,Rat.cast_div,mult_cast,Rat.cast_ofNat]
  positivity

theorem Source.translated (h : Source D j ρ) {r t U : ℝ} (hr : 0 < r) (ht : r ≤ t)
    (hu : normalized D j ρ r ≤ U) :
    normalized D j ρ t ≤ (factor j:ℝ)*adjust j t +
      (U - (factor j:ℝ)*adjust j r)*decay j r t := by
  have hp : 0 < (multiplier j:ℝ) := by rw [mult_cast]; positivity
  have hk : (multiplier j:ℝ)/ρ ≤ (factor j:ℝ) := by
    rw [factor,Rat.cast_div,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat]
    exact div_le_div_of_nonneg_left hp.le (by norm_num) h.pos.le
  have hh := mul_le_mul_of_nonneg_left (h.increase_le hr ht) (div_pos hp h.rpos).le
  have hn := hh.trans (mul_le_mul_of_nonneg_right hk (increase_nonneg j hr ht))
  have hd : 0 ≤ decay j r t := (Real.exp_pos _).le
  rw [increase] at hn
  rw [normalized] at hu ⊢
  simp only [div_eq_mul_inv] at hn hu ⊢
  linarith only [hn,mul_le_mul_of_nonneg_right hu hd]

structure Seed where
  r : ℚ
  u : ℚ
  deriving DecidableEq

def Seed.Valid (j : ℕ) (s : Seed) : Prop :=
  ∀ (D : Submodule ℤ Space) [DiscreteTopology D] [IsZLattice ℝ D]
    (ρ : ℝ), Source D j ρ → normalized D j ρ s.r ≤ (s.u:ℝ)

end
end Leech24.Auxiliary
