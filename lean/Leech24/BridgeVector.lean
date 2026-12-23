import Leech24.IntrusionOrtho

/-!
# The half-sum of the cross-cycle differences and its projection bounds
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

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}
variable {c g : Fin r} {v w f : Space} {B : ℝ}

def bridge (H : Hole Standard.Λ (Fin r) (Fin n)) (b c : Fin r) :=
  (1/2:ℝ) • (crossVec H b + crossVec H c)

omit [NeZero r] in
theorem Compact.bridge_basic (h : Compact r n) (hg : IsGram H.y) (hbc : b ≠ c) :
    (2:ℝ) • bridge H b c ∈ Standard.Λ ∧ q (bridge H b c) = 2 ∧
      ⟪bridge H b c,crossVec H b⟫ = 2 := by
  have h1 := h.short hg b
  have h2 := h.short hg c
  have ho := (cross_perp hg hbc 0).2.2
  unfold bridge
  rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,q_smul,q_add,h1.2,h2.2,ho,
    real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq,← q,h1.2,
    real_inner_comm (crossVec H b),ho]
  exact ⟨Standard.Λ.add_mem h1.1 h2.1,by norm_num,by norm_num⟩

omit [NeZero r] in
theorem Compact.bridge_bound (h : Compact r n) (hg : IsGram H.y) (hbc : b ≠ c)
    (g : Fin r) (j : Fin n) : |⟪bridge H b c,H.y g j⟫| ≤ 1 := by
  have hv : |(fProd j:ℝ)| ≤ 2 := by exact_mod_cast h.products.2.2.2.2 j
  rw [bridge,real_inner_smul_left,inner_add_left,crossProd hg,crossProd hg]
  by_cases hb : g=b
  · rw [if_pos hb,if_neg (hb ▸ hbc),add_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [hv]
  rw [if_neg hb,zero_add]
  split
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [hv]
  norm_num

omit [NeZero r] in
theorem bridge_perp (hg : IsGram H.y) (hab : a ≠ b) (hac : a ≠ c) (i : Fin n) :
    ⟪longVec H a i,bridge H b c⟫ = 0 ∧ ⟪skewVec H a i,bridge H b c⟫ = 0 := by
  have h1 := cross_perp hg hab i
  have h2 := cross_perp hg hac i
  simp only [bridge,real_inner_smul_right,inner_add_right,h1.1,h1.2.1,h2.1,h2.2.1,
    add_zero,mul_zero,and_self]

theorem long_first (hy : Level H y 1) (a : Fin r) (i : Fin n) :
    ⟪longVec H a i,y⟫ ≤ 28/n := by
  obtain ⟨j,hj⟩ := hy.label a
  have he (l : Fin n) : ⟪y,H.y a l⟫ ≤ 1/(n:ℝ) := by
    rw [hj]; exact sub_le_self _ (by split <;> norm_num)
  rw [real_inner_comm,longVec]
  simp only [inner_add_right,real_inner_smul_right,div_eq_mul_inv]
  simp only [div_eq_mul_inv] at he
  linarith only [he i,he (i+1),he (i+2),he (i+3)]

end
end Leech24.Intrusion
