import Leech24.GeometricCone

/-!
# Normalization identities on the probability simplex
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {s : Finset Node} {a b : ℝ}

namespace Moments

variable (M : Moments ν s a b)

def trace := ∫ t, (∑ k ∈ s, M.u t k ^ 2) / M.den t ∂ν
def Normalized (c r : ℝ) := ∀ᵐ t ∂ν, 0 < M.den t ∧ (∑ i ∈ s, M.u t i) = 1 ∧
  c * M.den t = r + ∑ i ∈ s, M.u t i ^ 2

theorem trace_eq : M.trace = s.card * a := by
  unfold trace
  simp only [Finset.sum_div,sq]
  rw [integral_finset_sum _ (fun k hk => M.int k hk k hk)]
  have he k (hk : k ∈ s) : (∫ t, M.u t k * M.u t k / M.den t ∂ν) = a :=
    (M.val k hk k hk).trans (if_pos rfl)
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]

def base (r : ℝ) (i j : Node) := r + if j = i then 1 else 0

theorem base_ratio (r : ℝ) (t : Ω) : M.ratio (base r) t =
    (r * (∑ i ∈ s, M.u t i)^2 + (∑ i ∈ s, M.u t i^2)) / M.den t := by
  have he i (hi : i ∈ s) :
      (∑ j ∈ s, base r i j * (M.u t i * M.u t j / M.den t)) =
        (r * M.u t i * (∑ j ∈ s, M.u t j) + M.u t i^2) / M.den t := by
    have hf j : base r i j * (M.u t i * M.u t j / M.den t) =
        (r * M.u t i * M.u t j + (if j = i then M.u t i^2 else 0)) / M.den t := by
      by_cases h : j = i
      · subst j; rw [base,if_pos rfl,if_pos rfl]; ring
      · rw [base,if_neg h,if_neg h]; ring
    simp only [hf,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_ite_eq',if_pos hi]
  rw [ratio,Finset.sum_congr rfl he,← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum]
  ring

theorem base_sum (r : ℝ) : second s a b (base r) =
    s.card*a + r*(s.card*a + s.card*((s.card:ℝ)-1)*b) := by
  have he i (hi : i ∈ s) : ∑ j ∈ s, base r i j = (s.card:ℝ)*r + 1 := by
    unfold base
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq',if_pos hi]
  rw [second,Finset.sum_congr rfl he]
  simp only [base,if_true,Finset.sum_const,nsmul_eq_mul]
  ring

theorem normalization [IsProbabilityMeasure ν] {c r : ℝ} (h : M.Normalized c r) :
    s.card*a + r*(s.card*a + s.card*((s.card:ℝ)-1)*b) = c := by
  have hh : (∫ t, M.ratio (base r) t ∂ν) = ∫ _ : Ω, c ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [h] with t ht
    rw [M.base_ratio,ht.2.1,one_pow,mul_one,← ht.2.2,mul_div_cancel_right₀ _ ht.1.ne']
  rw [M.mean,base_sum] at hh
  simpa using hh

def recast {a' b' : ℝ} (ha : a = a') (hb : b = b') : Moments ν s a' b' where
  u := M.u
  den := M.den
  int := M.int
  val := by rw [← ha,← hb]; exact M.val

end Moments

end
end Leech24.Angle
