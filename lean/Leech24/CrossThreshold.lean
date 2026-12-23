import Leech24.WorstDirection

/-!
# Attaining a tie and crossing any larger bound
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

theorem Family.allowance_lt (h : Family r n) (ht : Probability θ) : allowance n θ < 1 := by
  linarith only [h.allowance_small ht]

theorem Family.crossing (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hx : Level H x 1) {t : ℝ} (hu : 0 ≤ t) (hl : t ≤ 10001/10000) :
    ∃ P d, Equalizes H P d ∧ Worst H x θ (t*allowance n θ) P ∧
      gapValue H P d x θ = 2/(n:ℝ) * (1-t) := by
  have hp := h.allowance_pos ht
  have hs : t*allowance n θ < 1 :=
    (mul_le_mul_of_nonneg_right hl hp.le).trans_lt ((h.allowance_small ht).trans (by norm_num))
  obtain ⟨P,hP⟩ := h.realize hg ht hx (mul_nonneg hu hp.le) hs
  obtain ⟨d,hd,_⟩ := h.center hg P
  refine ⟨P,d,hd,hP,?_⟩
  rw [hP.gap h hg ht hx hd,mul_assoc,h.allowance_mul ht]
  ring

theorem Family.tie (h : Family r n) (hg : IsGram H.y) (ht : Probability θ) (hx : Level H x 1) :
    ∃ P d, Equalizes H P d ∧ Worst H x θ (allowance n θ) P ∧
      distanceSq P d x = ∑ a, θ a * radius H P d a := by
  obtain ⟨P,d,hd,hP,he⟩ := h.crossing hg ht hx zero_le_one (by norm_num)
  exact ⟨P,d,hd,by simpa using hP,sub_eq_zero.mp (by simpa only [sub_self,mul_zero] using he)⟩

theorem Family.enter (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hx : Level H x 1) (ht' : allowance n θ ^ 2 < s) :
    ∃ P d u, Equalizes H P d ∧ Worst H x θ u P ∧ relativeSize P ^ 2 < s ∧
      distanceSq P d x < ∑ a, θ a * radius H P d a := by
  have hp := h.allowance_pos ht
  have he := Real.lt_sqrt_of_sq_lt ht'
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min (h.allowance_lt ht) he)
  obtain ⟨P,hP⟩ := h.realize hg ht hx (hp.trans hu).le (lt_min_iff.mp hu').1
  obtain ⟨d,hd,_⟩ := h.center hg P
  refine ⟨P,d,u,hd,hP,?_,?_⟩
  · rw [hP.relative]
    exact (Real.lt_sqrt (hp.trans hu).le).mp (lt_min_iff.mp hu').2
  have hh := hP.gap h hg ht hx hd
  rw [gapValue,← h.allowance_mul ht] at hh
  linarith only [hh,mul_lt_mul_of_pos_right hu (h.norm_pos ht)]

end
end Leech24.ExteriorBounds
