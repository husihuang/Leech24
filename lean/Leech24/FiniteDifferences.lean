import Leech24.BinomialEnclosure

/-!
# Mixed barycentric moments from finite differences
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real MeasureTheory Set
variable {x y : ℝ} {p b : ℚ} {n : ℕ}

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def differences (n : ℕ) : ℕ → ℕ → ℚ
  | 0 => moment n
  | j+1 => fun i => differences n j i - differences n j (i+1)

def times (i j : ℕ) (v : Surface ι) := statistic v ^ i * (1 - statistic v) ^ j

theorem times_int (i j : ℕ) : Integrable (times i j) (law ι) := by
  apply (integrable_const (μ := law ι) (1:ℝ)).mono' (by unfold times; fun_prop)
  filter_upwards [law_sector ι] with v hv
  obtain ⟨hl,hu⟩ := statistic_range hv
  unfold times
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hl _) (pow_nonneg (sub_nonneg.mpr hu) _))]
  exact mul_le_one₀ (pow_le_one₀ hl hu) (pow_nonneg (sub_nonneg.mpr hu) _)
    (pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hl))

theorem integral_times (i j : ℕ) :
    ∫ v, times i j v ∂law ι = (differences (Fintype.card ι) j i:ℝ) := by
  induction j generalizing i with
  | zero => simpa [times,differences] using law_power ι i
  | succ j ih =>
    have he : times (ι := ι) i (j+1) = fun v => times i j v - times (i+1) j v := by
      ext v; unfold times; ring
    rw [he,integral_sub (times_int i j) (times_int (i+1) j),ih,ih,differences,Rat.cast_sub]

def argument (b : ℚ) (v : Surface ι) := (b:ℝ)*(1-statistic v)

theorem argument_int (b : ℚ) (j : ℕ) :
    Integrable (fun v => argument b v ^ j) (law ι) := by
  simpa [argument,mul_pow,times] using (times_int (ι := ι) 0 j).const_mul ((b:ℝ)^j)

theorem integral_arg (b : ℚ) (j : ℕ) :
    ∫ v, argument b v ^ j ∂law ι = ((b^j*differences (Fintype.card ι) j 0:ℚ):ℝ) := by
  rw [Rat.cast_mul,Rat.cast_pow,← integral_times,← integral_const_mul]
  simp [times,argument,mul_pow]

end
end Leech24.Dirichlet
