import Leech24.TailNorm

/-!
# No higher shell can maximize the normalized exterior norm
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

theorem Family.higher (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hx : Level H x k) (hk : 2 ≤ k) :
    ‖gapTensor H x θ‖ < k * cutoff n := by
  apply lt_of_le_of_lt (h.gap_le hg ht x)
  rw [hx.2]
  exact h.tail hk

theorem Level.positive (hx : Level H x k) : 1 ≤ k := by
  obtain ⟨j,hj,hq⟩ := hx.1.level
  have he := hq.2.symm.trans hx.2
  have hn := (len_pos n).ne'
  unfold sqRadius at he
  field_simp at he
  have he' : j = k := by exact_mod_cast (show (j:ℝ) = k by linarith only [he])
  exact he' ▸ hj

theorem Family.maximal (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hx : Level H x k) :
    ‖gapTensor H x θ‖ ≤ k * firstNorm n θ := by
  rcases hx.positive.eq_or_lt with he|hl
  · subst k
    rw [h.first_norm hg ht hx,Nat.cast_one,one_mul]
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  exact (h.higher hg ht hx (by omega)).le.trans (mul_le_mul_of_nonneg_left (h.cut_lt ht).le hk.le)

theorem Family.sole_max (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hx : Level H x k) :
    ‖gapTensor H x θ‖ = k * firstNorm n θ ↔ k = 1 := by
  constructor
  · intro he
    by_contra hn
    have hk := hx.positive
    have hh := h.higher hg ht hx (by omega)
    rw [he] at hh
    exact (mul_le_mul_of_nonneg_left (h.cut_lt ht).le (Nat.cast_nonneg k)).not_gt hh
  rintro rfl
  rw [Nat.cast_one,one_mul,h.first_norm hg ht hx]

end
end Leech24.ExteriorBounds
