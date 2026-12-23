import Leech24.ThetaTail

/-!
# Weight fourteen vanishes by a strict numerical contraction
-/
namespace Leech24.HarmonicTheta
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Gaussian Coordinates Cover
open Real (pi)
open Complex (I)
variable {L : Submodule ℤ Space} {w : ℂ} {d : Ax → ℝ}
  {B : OrthonormalBasis Ax ℝ Space} {t : ℝ} {x : Space}

theorem first_bound (h : Unimodular L) (B : OrthonormalBasis Ax ℝ Space)
    (hd : ∑ i, d i = 0) {M : ℝ} (hm : 0 ≤ M) (hf : ∀ k, ‖coef h B d k‖ ≤ M) :
    ‖coef h B d 1‖ ≤ M/19 := by
  have he := tail_bound hm hf (coef_zero h B d)
    (expansion h (w := 1) (by norm_num) B d) (ratio_le (by norm_num))
  rw [theta_one h B hd,zero_sub,norm_neg,norm_mul] at he
  exact le_of_mul_le_mul_right he (by rw [ratio_norm]; exact Real.exp_pos _)

theorem weighted_bound (h : Unimodular L) (B : OrthonormalBasis Ax ℝ Space)
    (hd : ∑ i, d i = 0) {M : ℝ} (hm : 0 ≤ M) (hf : ∀ k, ‖coef h B d k‖ ≤ M)
    (hw : 1 ≤ w.re) : ‖weighted L B d w‖ ≤ (2*M/19)*‖ratio w‖ := by
  have ht := tail_bound hm hf (coef_zero h B d)
    (expansion h (w := w) (by linarith) B d) (ratio_le hw)
  apply (norm_le_norm_sub_add (weighted L B d w) (coef h B d 1 * ratio w)).trans
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_right (first_bound h B hd hm hf) (norm_nonneg (ratio w))]

theorem vanishing (h : Unimodular L) (B : OrthonormalBasis Ax ℝ Space)
    (hd : ∑ i, d i = 0) (m : ℕ) : coef h B d m = 0 := by
  obtain ⟨t,ht,hf⟩ := sample_max (coef_sum h B d)
  have hw : 0 < (line t).re := by norm_num
  obtain ⟨hy,hscale⟩ := line_inv ht
  let M := ‖sample (coef h B d) t‖
  have hm : 0 ≤ M := norm_nonneg _
  have ha := weighted_bound h B hd hm hf hy
  have he : sample (coef h B d) t = weighted L B d (line t) := by
    simpa only [sample,ratio_line] using (expansion h hw B d).tsum_eq
  have hi : M ≤ 128 * (2*M/19) * (1/15) := by
    calc
      M = (128 * (line t)⁻¹.re^7) * ‖weighted L B d (line t)⁻¹‖ := by
        unfold M
        rw [he,transform h hw B hd,norm_mul,norm_neg,hscale]
      _ ≤ (128 * (line t)⁻¹.re^7) * ((2*M/19) * ‖ratio (line t)⁻¹‖) :=
        mul_le_mul_of_nonneg_left ha (by rw [← hscale]; exact norm_nonneg _)
      _ = 128 * (2*M/19) * ((line t)⁻¹.re^7 * ‖ratio (line t)⁻¹‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ratio_scaled hy) (by positivity)
  exact norm_le_zero_iff.mp ((hf m).trans (show M ≤ 0 by linarith))

end
end Leech24.HarmonicTheta
