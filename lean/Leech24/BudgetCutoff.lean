import Leech24.WeightSize
import Leech24.FiniteCutoff

/-!
# A universal cutoff at squared length eight under the displacement budget
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

variable {w : Fin r → Fin n → ℝ} {μ c ε a v M N : ℝ}

theorem amgm (ha : 0 < 1-u) (hv : 0 ≤ v) :
    sqrt (1-u)*sqrt (2+2*v) ≤ sqrt 2*(1+(v-u)/2) := by
  have hp : 0 ≤ 1+(v-u)/2 := by linarith only [ha,hv]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hp)
  rw [mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt (by linarith only [hv]),
    Real.sq_sqrt (by norm_num)]
  linarith only [sq_nonneg (u+v)]

theorem endpoint (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : 1 ≤ N)
    (hm : 0 ≤ M) (hb : M < 2*(1-(N+1)*u-N*v)) :
    0 < 1-u ∧
    sqrt (1-u)*sqrt (2+2*v) + M*sqrt 2/2 < 2*sqrt 2*(1-u) := by
  have h₁ := mul_le_mul_of_nonneg_right hn hu
  have h₂ := mul_le_mul_of_nonneg_right hn hv
  have ha : 0 < 1-u := by linarith only [hu,hv,hm,hb,h₁,h₂]
  have hc : 1+(v-u)/2 + M/2 < 2*(1-u) := by linarith only [hb,h₁,h₂,hu,hv]
  have he := mul_lt_mul_of_pos_left hc (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))
  exact ⟨ha,by linarith only [he,amgm ha hv]⟩

theorem eight_cut {R : ℝ} (ha : 0 < a) (hr : 0 ≤ R)
    (he : sqrt a*R+sqrt a*‖d‖ < 2*sqrt 2*a) :
    (R+‖d‖)^2/a < 8 := by
  rw [← mul_add] at he
  have hh := pow_lt_pow_left₀ he (by positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,Real.sq_sqrt ha.le,mul_pow,mul_pow,Real.sq_sqrt (by norm_num)] at hh
  rw [div_lt_iff₀ ha]
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [hh]

omit [NeZero r] in
theorem no_tail (hμ : 0 < μ) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hl : ∀ y, (1-c*μ)*q y ≤ q (P y))
    (hw : ∀ j i, 0 ≤ w j i) (hb : Hole.cost w < Hole.budget n μ c - ε)
    (he : ∀ y, 2*⟪P y,d⟫ = μ*H.response w y)
    (hy : 8 ≤ q y) : 2+ε*μ < distanceSq P d y := by
  have hn := len_pos n
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have ht : μ*n*Hole.cost w < 2*(1-((n:ℝ)+1)*(c*μ)-n*(ε*μ/2)) := by
    have hh := mul_lt_mul_of_pos_left hb (mul_pos hμ hn)
    unfold Hole.budget at hh
    field_simp at hh
    linarith only [hh]
  have hz := cost_nonneg hw
  obtain ⟨ha,hm⟩ := endpoint (mul_nonneg hc hμ.le) (by positivity) hn' (by positivity) ht
  rw [show 2+2*(ε*μ/2) = 2+ε*μ by ring] at hm
  have hs := shift_size ha hμ hl hw he
  have hu := eight_cut (d := d) (R := sqrt (2+ε*μ)) ha (Real.sqrt_nonneg _)
    (by linarith only [hs,hm])
  by_contra! h
  have hd : distanceSq P d y ≤ sqrt (2+ε*μ)^2 := by rw [Real.sq_sqrt (by positivity)]; exact h
  exact (hy.trans (cutoff ha (Real.sqrt_nonneg _) hl hd)).not_gt hu

end
end Leech24.Intrusion
