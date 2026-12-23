import Leech24.PositiveForm
import Leech24.Allowable

/-!
# Realizing the supporting direction at an actual first-shell point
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

structure Worst (H : Hole Standard.Λ (Fin r) (Fin n)) (x : Space) (θ : Fin r → ℝ)
    (u : ℝ) (P : Space ≃L[ℝ] Space) : Prop where
  mean_one : lambda P = 1
  size : anisotropy P = u
  direction : traceless P = (-(u / firstNorm n θ)) • gapTensor H x θ

theorem Family.realize (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hx : Level H x 1) (hl : 0 ≤ u) (hu : u < 1) :
    ∃ P, Worst H x θ u P := by
  let V := (-(u/firstNorm n θ)) • gapTensor H x θ
  have hs : ‖V‖ = u := by
    rw [show V = (-(u/firstNorm n θ)) • gapTensor H x θ from rfl,
      norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg hl (h.norm_pos ht).le),
      h.first_norm hg ht hx,div_mul_cancel₀ _ (h.norm_pos ht).ne']
  have hv : Sym V := (sym_gap _ _ _).mul _
  obtain ⟨P,hp⟩ := realize_error hv (hs.trans_lt hu)
  have he : traceH P.toLinearMap = 0 := by
    rw [← err_trace,hp]
    unfold V gapTensor
    rw [real_inner_smul_left,no_trace,mul_zero]
  have hh : traceless P = V := by
    rw [traceless,traceFree,he,zero_div,zero_smul,sub_zero,hp]
  exact ⟨P,⟨by rw [lambda,he,zero_div,add_zero],
    by rw [anisotropy,hh,hs],hh⟩⟩

omit [NeZero n] [NeZero r] in
theorem Worst.relative (hp : Worst H x θ u P) : relativeSize P = u := by
  rw [relativeSize,hp.size,hp.mean_one,div_one]

theorem Worst.gap (hp : Worst H x θ u P)
    (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hx : Level H x 1) (hd : Equalizes H P d) :
    gapValue H P d x θ = 2/(n:ℝ) - u*firstNorm n θ := by
  rw [h.equation_F12 hg ht hd,hp.direction,hp.mean_one,real_inner_smul_left,
    real_inner_self_eq_norm_sq,h.first_norm hg ht hx,hx.2,sqRadius,Nat.cast_one]
  have he := (h.norm_pos ht).ne'
  field_simp
  ring

end
end Leech24.ExteriorBounds
