import Leech24.InversionBound

/-!
# Controlling the tail by extracting coefficients from the boundary line
-/
namespace Leech24.HarmonicTheta
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Gaussian Coordinates Cover
open Real (pi)
open Complex (I)

theorem tail_bound {f : ℕ → ℂ} {a z : ℂ} {M : ℝ} (hm : 0 ≤ M) (hf : ∀ k, ‖f k‖ ≤ M)
    (h0 : f 0 = 0) (hs : HasSum (fun k => f k * z^k) a) (hz : ‖z‖ ≤ 1/20) :
    ‖a - f 1*z‖ ≤ M/19*‖z‖ := by
  have he := hs.summable.sum_add_tsum_nat_add 2
  rw [hs.tsum_eq] at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h0,zero_mul,zero_add,pow_one] at he
  have hs' : Summable (fun n : ℕ => f (n+2) * z^(n+2)) :=
    (summable_nat_add_iff (f := fun n => f n * z^n) 2).mpr hs.summable
  have hg := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/20 by norm_num) (by norm_num)
  have ht (n : ℕ) : ‖f (n+2) * z^(n+2)‖ ≤ M*‖z‖*(1/20)*(1/20)^n := by
    rw [norm_mul,norm_pow,show ‖z‖^(n+2) = ‖z‖*‖z‖*‖z‖^n by ring,
      ← mul_assoc,← mul_assoc]
    gcongr
    exact hf _
  rw [← he,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm hs'.norm).trans
  apply (hs'.norm.tsum_le_tsum ht (hg.mul_left _)).trans
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact le_of_eq (by ring)

theorem sample_max {f : ℕ → ℂ} (hf : Summable f) :
    ∃ t ∈ Set.Icc (-1/2:ℝ) (1/2), ∀ m, ‖f m‖ ≤ ‖sample f t‖ := by
  have hc : Continuous (sample f) := by
    exact continuous_tsum (f := fun k t => f k * phase t ^ k)
      (fun k => by unfold phase; fun_prop) hf.norm (fun k t => by simp)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (-1/2:ℝ) (1/2)).Nonempty from ⟨0,by norm_num⟩) hc.norm.continuousOn
  refine ⟨t,ht,fun m => ?_⟩
  rw [← project f hf m]
  have hh (s : ℝ) (hs : s ∈ Set.uIoc (-1/2:ℝ) (1/2)) :
      ‖sample f s * phase (-(m:ℝ)*s)‖ ≤ ‖sample f t‖ := by
    rw [Set.uIoc_of_le (by norm_num)] at hs
    simpa using (show ‖sample f s‖ ≤ ‖sample f t‖ from hm (Set.Ioc_subset_Icc_self hs))
  simpa only [show |(1/2:ℝ) - -1/2| = 1 by norm_num,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hh

end
end Leech24.HarmonicTheta
