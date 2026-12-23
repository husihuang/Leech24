import Leech24.FlexibleRayleigh

/-!
# Spectral lower bound via the row at the distinguished column
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

def row0 (f : Ax → Space) : Space :=
  WithLp.toLp 2 fun i => if i = 0 then 0 else 2*⟪f 0,f i⟫

theorem Prepared.row0_sq (a : Prepared f t s) : q (row0 f) ≤ 0.048 := by
  have h (i : Ax) : (row0 f i)^2 ≤ 1.185*price s (t i) := by
    change (if i = 0 then (0:ℝ) else 2*⟪f 0,f i⟫)^2 ≤ _
    have h₁ := a.den i
    have hn : 0 ≤ price s (t i) := by unfold price; positivity
    by_cases hi : i = 0
    · rw [if_pos hi]; norm_num; positivity
    rw [if_neg hi]
    have ht := a.pair 0 i (Ne.symm hi)
    rw [a.first] at ht
    have hh : |2*⟪f 0,f i⟫| ≤ t i+s := by
      rw [abs_mul,abs_of_pos zero_lt_two]; linarith only [ht,a.pos]
    rw [← sq_abs]
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) hh 2)
    have hu := mul_le_mul_of_nonneg_right (show 1+t i ≤ 1.185 by linarith only [a.tight i]) hn
    rw [price,mul_div_cancel₀ _ h₁.ne'] at hu
    exact hu
  rw [q_coord]
  apply le_trans (Finset.sum_le_sum (fun i _ => h i))
  rw [← Finset.mul_sum]
  have he := a.equation16
  unfold room at he
  linarith only [he,a.small]

theorem row0_eval (f : Ax → Space) (y : Space) (hy : y 0 = 0) :
    ⟪row0 f,y⟫ = 2*⟪f 0,synth f y⟫ := by
  rw [coords_inner,synth_apply,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right]
  by_cases h : i = 0
  · subst i; simp [hy]
  simp [row0,h]; ring

theorem Prepared.spectral (a : Prepared f t s) (x : Space) :
    0.49*q x ≤ q (synth f x) := by
  rcases le_total (2*(x 0)^2) (q x) with h|h
  · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (q_nonneg _)) (a.spectral_half x h)
  let y := x - x 0 • basisVec 0
  have hy : y 0 = 0 := by simp [y,basis_at]
  have he : x = x 0 • basisVec 0 + y := (add_sub_cancel _ _).symm
  have hq : q x = (x 0)^2 + q y := by
    have hi := q_sub x (x 0 • basisVec 0)
    rw [q_smul,basis_norm,real_inner_smul_right,coord_right] at hi
    unfold y
    linarith only [hi]
  have hv := (inner_sq_le (row0 f) y).trans
    (mul_le_mul_of_nonneg_right a.row0_sq (q_nonneg y))
  rw [row0_eval f y hy] at hv
  have ht := a.spectral_half y (by rw [hy]; simpa using q_nonneg y)
  have hw := congrArg (synth f) he
  rw [map_add,map_smul,synth_basis] at hw
  rw [hw,q_add,real_inner_smul_left,q_smul,a.norm,a.first]
  linarith only [h,hq,hv,ht,sq_nonneg (x 0/2+2*⟪f 0,synth f y⟫),
    mul_le_mul_of_nonneg_right a.small (sq_nonneg (x 0)),q_nonneg y]

theorem Prepared.inj (a : Prepared f t s) : Function.Injective (synth f) := by
  intro x y he
  by_contra hn
  have hh := a.spectral (x-y)
  rw [map_sub,he,sub_self,q_zero] at hh
  exact (not_lt.mpr hh) (mul_pos (by norm_num) (q_pos (sub_ne_zero.mpr hn)))

def Prepared.map (a : Prepared f t s) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofInjectiveEndo (synth f) a.inj).toContinuousLinearEquiv

theorem Prepared.map_apply (a : Prepared f t s) (x : Space) :
    a.map x = synth f x := rfl

end
end Leech24.Extraction.Flexible
