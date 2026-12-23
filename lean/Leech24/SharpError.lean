import Leech24.CrossThreshold

/-!
# Attaining the displacement term in (F15)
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

variable {A : Space →ₗ[ℝ] Space} {i₁ j₁ : Ax}

theorem pull_surj (P : Space ≃L[ℝ] Space) : Function.Surjective (pull P) :=
  (LinearMap.injective_iff_surjective (f := LinearMap.adjoint P.toLinearMap)).mp (pull_inj P)

theorem move_along (P : Space ≃L[ℝ] Space) (d : Space) (hx : 0 < q x) (ht : 0 ≤ t) :
    ∃ e, ‖pull P e - pull P d‖ = t ∧ ⟪x,pull P e - pull P d⟫ = ‖x‖*t := by
  have hn := norm_pos_iff.mpr (show x ≠ 0 from fun he => by rw [he,q_zero] at hx; exact lt_irrefl _ hx)
  obtain ⟨e,he⟩ := pull_surj P ((t/‖x‖) • x + pull P d)
  refine ⟨e,?_⟩
  rw [he,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht hn.le),
    div_mul_cancel₀ _ hn.ne',real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact ⟨rfl,by field_simp⟩

theorem Family.sharp_F15 (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hx : Level H x 1) (hl : 0 ≤ u) (hu : u < 1) (he : 0 ≤ t) :
    ∃ P d e, Equalizes H P d ∧ lambda P = 1 ∧ anisotropy P = u ∧
      ‖pull P e - pull P d‖ = t ∧
      gapValue H P e x θ = 2/(n:ℝ) - u*firstNorm n θ - 2*sqrt (sqRadius n 1)*t := by
  obtain ⟨P,hP⟩ := h.realize hg ht hx hl hu
  obtain ⟨d,hd,_⟩ := h.center hg P
  have hp : 0 < q x := by rw [hx.2,sqRadius]; positivity
  obtain ⟨e,hh,hi⟩ := move_along P d hp he
  refine ⟨P,d,e,hd,hP.mean_one,hP.size,hh,?_⟩
  rw [gap_move ht H P e d,hP.gap h hg ht hx hd,hi,← hx.2,q,Real.sqrt_sq (norm_nonneg x),mul_assoc]

end
end Leech24.ExteriorBounds
