import Leech24.EulerPacket
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Differentiating arbitrary polynomial-weighted theta series
-/
namespace Leech24.Laguerre
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Intermediate Polynomial
open Real (pi exp)
variable {P H Q K : ℝ[X]} {s t a b x : ℝ}
variable (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]

theorem uniform (P : ℝ[X]) (hs : 0 < s) :
    ∃ f : L → ℝ, Summable f ∧ ∀ v : L, ∀ t ∈ Set.Ioo (-1:ℝ) 1,
      ‖packet P (s*exp t) (q v.val)‖ ≤ f v := by
  obtain ⟨R,hR,h⟩ := value_bound P
  refine ⟨_,(exp_sum L (show 0 < s * exp (-1)/2 by positivity)).mul_left
    ((s*exp 1)^6 * R),fun v t ht => ?_⟩
  have hq := q_nonneg v.val
  have ha := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2.le) hs.le
  have hb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.1.le) hs.le
  rw [Real.norm_eq_abs,packet,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (s*exp t)^6),
    mul_assoc ((s*exp 1)^6) R]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ha 6) ?_ (abs_nonneg _) (by positivity)
  apply (h _ (by positivity)).trans
  apply mul_le_mul_of_nonneg_left _ hR
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hb hq]

theorem scaled_deriv (P : ℝ[X]) (hs : 0 < s) :
    HasDerivAt (fun t => scaled L P (s*exp t)) (scaled L (D P) s) 0 := by
  obtain ⟨f,hf,ht⟩ := uniform L (D P) hs
  have h₀ : (0:ℝ) ∈ Set.Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hh : Summable fun v : L => packet P (s*exp 0) (q v.val) := by
    simp only [s_packet]
    exact (scaled_sum L P hs).summable
  have hg := hasDerivAt_tsum_of_isPreconnected
    (g := fun v : L => fun t => packet P (s*exp t) (q v.val))
    (g' := fun v : L => fun t => packet (D P) (s*exp t) (q v.val))
    hf isOpen_Ioo isPreconnected_Ioo (fun v t _ => packet_deriv _ _ _ t) ht h₀ hh h₀
  simp only [Real.exp_zero,mul_one,packet,tsum_mul_left] at hg
  exact hg

end
end Leech24.Laguerre
