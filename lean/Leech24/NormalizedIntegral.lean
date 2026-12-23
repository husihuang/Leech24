import Leech24.SeriesIntegral

/-!
# Bounds for the two normalization constants and their adjacent moments
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real MeasureTheory Set
variable {x y : ℝ} {p b : ℚ} {n : ℕ}

variable {ι : Type*} [Fintype ι] [Nonempty ι] {v : Surface ι}

def shape (p b : ℚ) (v : Surface ι) := (1-argument b v)^(-(p:ℝ))

def Z (ι : Type*) [Fintype ι] (p b : ℚ) := ∫ v, shape p b v ∂law ι

def Range (b : ℚ) := 0 ≤ b ∧ b ≤ 2/3

instance (b : ℚ) : Decidable (Range b) := by unfold Range; infer_instance

theorem arg_range (hb : Range b) (hv : v ∈ sector ι) :
    0 ≤ argument b v ∧ argument b v ≤ 2/3 := by
  have hp : 0 ≤ (b:ℝ) := by exact_mod_cast hb.1
  obtain ⟨hl,hu⟩ := statistic_range hv
  exact ⟨mul_nonneg hp (sub_nonneg.mpr hu),
    (mul_le_of_le_one_right hp (sub_le_self _ hl)).trans
      (by simpa using (Rat.cast_le (K := ℝ)).mpr hb.2)⟩

theorem arg_pos (hb : Range b) (hv : v ∈ sector ι) : 0 < 1-argument b v := by
  linarith only [(arg_range hb hv).2]

theorem shape_pos (p : ℚ) (hb : Range b) (hv : v ∈ sector ι) : 0 < shape p b v :=
  rpow_pos_of_pos (arg_pos hb hv) _

omit [Nonempty ι] in
@[fun_prop] theorem measurable_shape (p b : ℚ) : Measurable (shape (ι := ι) p b) := by
  unfold shape argument
  fun_prop

theorem shape_int (hp : 0 ≤ p) (hb : Range b) :
    Integrable (shape p b) (law ι) := by
  apply (integrable_const (μ := law ι) ((1/3:ℝ)^(-(p:ℝ)))).mono' (by fun_prop)
  filter_upwards [law_sector ι] with v hv
  rw [Real.norm_of_nonneg (shape_pos p hb hv).le]
  apply rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/3) _ (neg_nonpos.mpr (by exact_mod_cast hp))
  linarith only [(arg_range hb hv).2]

theorem Z_bounds (ι : Type*) [Fintype ι] [Nonempty ι] (h : permitted p n) (hb : Range b) :
    (numeric (Fintype.card ι) p b n 0:ℝ) ≤ Z ι p b ∧
    Z ι p b ≤ (numeric (Fintype.card ι) p b n 6:ℝ) := by
  have hl := shape_int (ι := ι) h.1 hb
  rw [← poly_integral,← poly_integral,Rat.cast_zero,Rat.cast_ofNat]
  constructor
  · apply integral_mono_ae (poly_int _ _ _ _) hl
    filter_upwards [law_sector ι] with v hv
    exact (poly_bounds h (arg_range hb hv).1 (arg_range hb hv).2).1
  apply integral_mono_ae hl (poly_int _ _ _ _)
  filter_upwards [law_sector ι] with v hv
  exact (poly_bounds h (arg_range hb hv).1 (arg_range hb hv).2).2

end
end Leech24.Dirichlet
