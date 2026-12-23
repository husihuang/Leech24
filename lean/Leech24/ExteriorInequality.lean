import Leech24.ExteriorIdentity
import Leech24.ExteriorMaximum

/-!
# All-shell estimates at the equalizing center and under displacement, (F14)–(F15)
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


variable {m : Fin r → Fin n → ℕ}

variable {V W : Tensor} {s t u : ℝ}

variable {d e : Space}

theorem Family.equation_F14 (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hd : Equalizes H P d) (hx : Level H x k) :
    k * (2*lambda P/n - anisotropy P * firstNorm n θ) ≤ gapValue H P d x θ := by
  have hm := mul_le_mul_of_nonneg_left (h.maximal hg ht hx) (norm_nonneg (traceless P))
  have hi := (abs_le.mp ((abs_real_inner_le_norm _ _).trans hm)).1
  rw [h.equation_F12 hg ht hd,hx.2,sqRadius,anisotropy]
  simp only [div_eq_mul_inv]
  linarith only [hi]

omit [NeZero n] [NeZero r] in
theorem gap_move (ht : Probability θ) (H : Hole Standard.Λ (Fin r) (Fin n))
    (P : Space ≃L[ℝ] Space) (e d x : Space) :
    gapValue H P e x θ = gapValue H P d x θ - 2*⟪x,pull P e - pull P d⟫ := by
  simp only [gapValue,distanceSq,q_sub,radius,inner_sub_right,pull_eq,mul_add,
    sum_add_distrib,← sum_mul,ht.mass,one_mul]
  ring

theorem Level.norm_le (hx : Level H x k) :
    ‖x‖ ≤ k * sqrt (sqRadius n 1) := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast hx.positive
  have hs : 0 ≤ sqRadius n 1 := by unfold sqRadius; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hs,← q,hx.2]
  simp only [sqRadius,Nat.cast_one,div_eq_mul_inv]
  have ht := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ k^2 by nlinarith)
    (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  nlinarith only [ht,hk]

theorem Family.equation_F15 (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hd : Equalizes H P d) (hx : Level H x k) (e : Space) :
    k * (2*lambda P/n - anisotropy P * firstNorm n θ -
      2*sqrt (sqRadius n 1)*‖pull P e - pull P d‖) ≤ gapValue H P e x θ := by
  rw [gap_move ht H P e d]
  have hh := (real_inner_le_norm x (pull P e - pull P d)).trans
    (mul_le_mul_of_nonneg_right hx.norm_le (norm_nonneg _))
  linarith only [hh,h.equation_F14 hg ht hd hx]

end
end Leech24.ExteriorBounds
