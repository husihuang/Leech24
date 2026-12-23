import Leech24.PositiveSphere

/-!
# Recovering the barycentric moments by radial integration
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

variable {v : Surface ι}

omit [Nonempty ι] in
theorem kernel_zero_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    kernel 0 x = exp (-(∑ i, x i)) := by
  have he i : weight 0 (x i) = exp (-x i) := by simp [weight,hx i]
  simp only [kernel,Pi.zero_apply,he,← exp_sum,Finset.sum_neg_distrib]

omit [Nonempty ι] in
theorem mixed_scaled (hv : v ∈ sector ι) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    mixed Finset.univ k 0 (r • v.val) =
      (squares Finset.univ v.val)^k * (r^(2*k)*exp (-(total v*r))) := by
  have hx i : 0 < (r • v.val) i := mul_pos hr (hv i)
  have hs : squares Finset.univ (r • v.val) = r^2 * squares Finset.univ v.val := by
    simp [squares,mul_pow,Finset.mul_sum]
  rw [mixed,hs,kernel_zero_pos hx,mul_pow,pow_mul]
  simp only [total,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  ring_nf

omit [Nonempty ι] in
theorem mixed_outside (hv : v ∉ sector ι) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    mixed Finset.univ k 0 (r • v.val) = 0 := by
  have hh : ¬∀ i, 0 < v.val i := hv
  obtain ⟨i,hi⟩ := not_forall.mp hh
  have hn : ¬0 < (r • v.val) i := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp hi))
  rw [mixed,kernel,Finset.prod_eq_zero (Finset.mem_univ i) (by exact indicator_of_notMem (show (r • v.val) i ∉ Ioi 0 from hn) _),mul_zero]

def degree (n k : ℕ) := n-1+2*k

theorem integrate_mixed (v : Surface ι) (k : ℕ) :
    (∫ r : ℝ in Ioi 0, r^(Fintype.card ι - 1) * mixed Finset.univ k 0 (r • v.val)) =
    (sector ι).indicator (fun v => (squares Finset.univ v.val)^k *
      ((1/total v)^(degree (Fintype.card ι) k+1)*((degree (Fintype.card ι) k).factorial:ℝ))) v := by
  by_cases hv : v ∈ sector ι
  · rw [indicator_of_mem hv,← gamma_pow _ (total_pos hv),← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [mixed_scaled hv (mem_Ioi.mp hr),degree,pow_add]
    ring
  rw [indicator_of_notMem hv]
  exact setIntegral_eq_zero_of_forall_eq_zero fun r hr => by rw [mixed_outside hv (mem_Ioi.mp hr),mul_zero]

def density (v : Surface ι) :=
  (((Fintype.card ι-1).factorial:ℝ)) * (1/total v)^(Fintype.card ι)

def moment (n k : ℕ) : ℚ :=
  raw n k * (n-1).factorial / (degree n k).factorial

theorem density_power (ι : Type*) [Fintype ι] [Nonempty ι] (k : ℕ) :
    (∫ v : Surface ι, density v * (statistic v)^k ∂sphereMeasure ι) =
      (moment (Fintype.card ι) k:ℝ) := by
  let n := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  have he : degree n k + 1 = n + 2*k := by unfold degree; omega
  have hh := evaluation (Finset.card_univ (α := ι)) k
  rw [mom,polar (mixed_int _ _ _),finrank_pi] at hh
  simp_rw [integrate_mixed] at hh
  rw [integral_indicator (sector_open ι).measurableSet] at hh
  simp only [moment,Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,← hh,
    ← integral_mul_const,← integral_div]
  apply setIntegral_congr_fun (sector_open ι).measurableSet
  intro v hv
  have ht := total_pos hv
  dsimp only
  rw [density,stat_normal,he,pow_add,pow_mul]
  have hp : 0 < ((degree n k).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp
  ring

end
end Leech24.Dirichlet
