import Leech24.FirstNorm

/-!
# A uniform separation between the first exterior shell and every higher shell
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

def cutoff (n : ℕ) : ℝ := if n=7 then 4.20 else if n=9 then 4.67 else 9.38

def tailSq (n : ℕ) (d : ℝ) := (6*rowBound n-1)*d + 6/n

theorem Family.tail_test (h : Family r n) :
    0 < cutoff n ∧ 0 ≤ 6*rowBound n-1 ∧
    0 < 2*cutoff n - sqRadius n 2 ∧
    tailSq n (sqRadius n 2) < (2*cutoff n - sqRadius n 2)^2 ∧
    cutoff n ^ 2 < firstSq r n (1/(r:ℝ)) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [cutoff,sqRadius,tailSq,rowBound,absSum,firstSq,rowSquare,sqSum,diagGreen]

theorem Family.cut_lt (h : Family r n) (ht : Probability θ) :
    cutoff n < firstNorm n θ := by
  have he : firstSq r n (1/(r:ℝ)) ≤ firstSq r n (sqMass θ) := by
    rw [h.equation_F13,h.equation_F13]
    linarith only [mul_le_mul_of_nonneg_left ht.lower
      (div_nonneg (by norm_num : (0:ℝ) ≤ 6) (len_pos n).le)]
  exact Real.lt_sqrt_of_sq_lt (h.tail_test.2.2.2.2.trans_le he)

theorem Family.norm_pos (h : Family r n) (ht : Probability θ) : 0 < firstNorm n θ :=
  h.tail_test.1.trans (h.cut_lt ht)

theorem Family.norm_sq (h : Family r n) (ht : Probability θ) :
    firstNorm n θ ^ 2 = firstSq r n (sqMass θ) :=
  Real.sq_sqrt (Real.sqrt_pos.mp (h.norm_pos ht)).le

omit [NeZero n] in
theorem radius_growth (n : ℕ) (hk : 2 ≤ k) :
    sqRadius n k ≤ k/2 * sqRadius n 2 := by
  have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold sqRadius
  push_cast
  simp only [div_eq_mul_inv]
  linarith only [hh]

theorem Family.tail (h : Family r n) (hk : 2 ≤ k) :
    sqRadius n k + sqrt (tailSq n (sqRadius n k)) < k * cutoff n := by
  have hc : 1 ≤ (k:ℝ)/2 := by
    linarith only [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have hp : 0 < (k:ℝ)/2 := by linarith
  have hd : 0 ≤ sqRadius n 2 := by unfold sqRadius; positivity
  have he : sqRadius n k ≤ ((k:ℝ)/2)^2 * sqRadius n 2 :=
    (radius_growth n hk).trans (mul_le_mul_of_nonneg_right (by nlinarith) hd)
  obtain ⟨_,hj,hp',hu,_⟩ := h.tail_test
  have hs : tailSq n (sqRadius n k) < ((k:ℝ)/2 * (2*cutoff n - sqRadius n 2))^2 := by
    rw [mul_pow]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hu (sq_pos_of_ne_zero hp.ne'))
    unfold tailSq
    have hn : 0 ≤ 6/(n:ℝ) := by positivity
    have hx := mul_le_mul_of_nonneg_right (show 1 ≤ ((k:ℝ)/2)^2 by nlinarith) hn
    linarith only [mul_le_mul_of_nonneg_left he hj,hx]
  have hb := Real.sqrt_lt' (mul_pos hp hp') |>.mpr hs
  linarith only [hb,radius_growth n hk]

end
end Leech24.ExteriorBounds
