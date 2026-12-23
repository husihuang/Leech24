import Leech24.ExteriorTable

/-!
# Sufficiency of each sharp threshold, with strict comparisons in the interior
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

theorem lambda_pos (P : Space ≃L[ℝ] Space) : 0 < lambda P := by
  have hp (i : Ax) : 0 < q (P.toLinearMap (basisVec i)) := by
    apply q_pos
    intro he
    have hi := P.injective (he.trans (map_zero P).symm)
    have hh := basis_norm i
    rw [hi,q_zero] at hh
    norm_num at hh
  have hh := sum_pos (s := univ) (fun i _ => hp i) univ_nonempty
  simp only [lambda,traceH,devDiag,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card Ax = 24 from Fintype.card_fin _]
  push_cast at hh ⊢
  linarith only [hh]

def relativeSize (P : Space ≃L[ℝ] Space) := anisotropy P / lambda P

theorem relative_nonneg (P : Space ≃L[ℝ] Space) : 0 ≤ relativeSize P :=
  div_nonneg (norm_nonneg _) (lambda_pos P).le

theorem Family.margin_eq (h : Family r n) (ht : Probability θ) (P : Space ≃L[ℝ] Space) :
    2*lambda P/n - anisotropy P*firstNorm n θ =
    (allowance n θ - relativeSize P) * firstNorm n θ * lambda P := by
  rw [sub_mul,h.allowance_mul ht,relativeSize]
  have hp := (lambda_pos P).ne'
  have hn := (len_pos n).ne'
  field_simp

theorem Family.all_levels (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hd : Equalizes H P d) (hs : relativeSize P ≤ allowance n θ) (hx : Outer H x) :
    (∑ a, θ a * radius H P d a) ≤ distanceSq P d x ∧
    (relativeSize P < allowance n θ → (∑ a, θ a * radius H P d a) < distanceSq P d x) := by
  obtain ⟨k,hk,hl⟩ := hx.level
  have hh := h.equation_F14 hg ht hd hl
  rw [h.margin_eq ht,gapValue] at hh
  have hp := h.norm_pos ht
  have hL := lambda_pos P
  have he : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  constructor
  · apply sub_nonneg.mp
    exact le_trans (mul_nonneg he.le
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) hp.le) hL.le)) hh
  intro hs'
  apply sub_pos.mp
  exact lt_of_lt_of_le (mul_pos he (mul_pos (mul_pos (sub_pos.mpr hs') hp) hL)) hh

theorem Family.all_cycles (h : Family r n) (hg : IsGram H.y) (hd : Equalizes H P d)
    (hs : relativeSize P ≤ allowance n (atom a)) (hx : Outer H x) :
    radius H P d a ≤ distanceSq P d x ∧
    (relativeSize P < allowance n (atom a) → radius H P d a < distanceSq P d x) := by
  simpa [atom,ite_mul] using h.all_levels hg (atom_prob a) hd hs hx

end
end Leech24.ExteriorBounds
