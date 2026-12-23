import Leech24.LogQuadrature

/-!
# Entropy and volume loss of the nonuniform weights

The endpoints are bounded by a scaled logarithmic tangent and by
seven terms of the exponential series. The behavior between the
endpoints follows from the derivative signs.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace LogBounds
open Real Set

variable {x y : ℝ}

theorem log_lower (hx : 0 < x) : 1 - 1/x ≤ log x := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at h
  rw [one_div]
  linarith

def volumeLoss (t : ℝ) := log (1-t)+t+0.783*t^2
def volumeSlope (t : ℝ) := t*(0.566-1.566*t)/(1-t)

theorem volume_deriv (hx : x < 1) : HasDerivAt volumeLoss (volumeSlope x) x := by
  have hp := sub_pos.mpr hx
  have hd := hasDerivAt_id' x
  have hlog := (hd.const_sub 1).log hp.ne'
  convert (hlog.add hd).add ((hd.pow 2).const_mul 0.783) using 1
  unfold volumeSlope
  simp only [Nat.cast_ofNat]
  field_simp
  ring

theorem volume_end : 0 ≤ volumeLoss 0.5094 := by
  have h : 1/(1 - (0.5094 : ℝ)) ≤ exp 0.7125 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.7125) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hl := (log_le_iff_le_exp (by norm_num : 0 < 1/(1 - (0.5094 : ℝ)))).mpr h
  rw [one_div,log_inv] at hl
  unfold volumeLoss
  linarith

theorem volume_log (hx : x ≤ 0.5094) : -x-0.783*x^2 ≤ log (1-x) := by
  have h₀ : volumeLoss 0 = 0 := by simp [volumeLoss]
  suffices 0 ≤ volumeLoss x by unfold volumeLoss at this; linarith
  rcases le_total x 0 with h | h
  · rw [← h₀]
    refine decreasing h (f' := volumeSlope)
      (fun t ht => volume_deriv (by linarith [ht.2])) ?_
    intro t ht
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ht.2 (by linarith [ht.2])) (by linarith [ht.2])
  rcases le_total (1.566*x) 0.566 with h₁ | h₁
  · rw [← h₀]
    refine increasing h (f' := volumeSlope)
      (fun t ht => volume_deriv (by linarith [ht.2])) ?_
    intro t ht
    exact div_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (by linarith [ht.2])
  · refine volume_end.trans (decreasing hx (f' := volumeSlope)
      (fun t ht => volume_deriv (by linarith [ht.2])) ?_)
    intro t ht
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (h.trans ht.1) (by linarith [ht.1])) (by linarith [ht.2])

def entropyLoss (t : ℝ) := 0.82*t^2-(1-t)*log (1-t)-t
def entropySlope (t : ℝ) := 1.64*t+log (1-t)

theorem entropy_deriv (hx : x < 1) : HasDerivAt entropyLoss (entropySlope x) x := by
  have hp := sub_pos.mpr hx
  have hd := hasDerivAt_id' x
  have hlog := (hd.const_sub 1).log hp.ne'
  convert (((hd.pow 2).const_mul 0.82).sub ((hd.const_sub 1).mul hlog)).sub hd using 1
  unfold entropySlope
  simp only [Nat.cast_ofNat]
  field_simp
  ring

theorem entropy_end : 0 ≤ entropyLoss 0.882 := by
  have h₁ := log_lower (by norm_num : (0:ℝ) < 1.044)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1-0.882)*1.044^50)
  rw [log_mul (by norm_num) (by norm_num),log_pow] at h₂
  unfold entropyLoss
  norm_num at h₁ h₂ ⊢
  linarith

theorem entropy_right (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1)
    (hs : entropySlope x < 0) : entropySlope y ≤ 0 := by
  have hp : 0 < 1-x := by linarith
  have hq := sub_pos.mpr hy
  unfold entropySlope at *
  have hl := log_lower hp
  have he : 1.64*(1-x) < 1 := by
    by_contra! h
    have hb := (lt_div_iff₀ hp).mp (by linarith : 1.64*x+1 < 1/(1-x))
    nlinarith [mul_le_mul_of_nonneg_right h hx]
  have hd := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at hd
  have hlim : (1-y)/(1-x)-1 ≤ 1.64*(x-y) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonpos_right he.le (sub_nonpos.mpr hxy)]
  linarith

theorem entropy_log (hx : x ≤ 0.882) : (1-x)*log (1-x)+x ≤ 0.82*x^2 := by
  have h₀ : entropyLoss 0 = 0 := by simp [entropyLoss]
  suffices 0 ≤ entropyLoss x by unfold entropyLoss at this; linarith
  rcases le_total x 0 with h | h
  · rw [← h₀]
    refine decreasing h (f' := entropySlope)
      (fun t ht => entropy_deriv (by linarith [ht.2])) ?_
    intro t ht
    unfold entropySlope
    linarith [ht.2,log_le_sub_one_of_pos (by linarith [ht.2] : 0 < 1-t)]
  by_cases he : ∀ t ∈ Icc 0 x, 0 ≤ entropySlope t
  · rw [← h₀]
    exact increasing h (fun t ht => entropy_deriv (by linarith [ht.2])) he
  push Not at he
  obtain ⟨s,hs,h'⟩ := he
  exact entropy_end.trans (decreasing hx (f' := entropySlope)
    (fun t ht => entropy_deriv (by linarith [ht.2]))
    (fun t ht => entropy_right hs.1 (hs.2.trans ht.1) (by linarith [ht.2]) h'))

end LogBounds

end
end Leech24.Angle
