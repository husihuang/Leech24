import Leech24.ExteriorInequality

/-!
# All constants and thresholds in Tables F1 and F2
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

def allowance (n : ℕ) (θ : Fin r → ℝ) := (2/n : ℝ) / firstNorm n θ
def boundSq (r n : ℕ) (v : ℝ) := (2/n : ℝ)^2 / firstSq r n v

theorem Family.allowance_sq (h : Family r n) (ht : Probability θ) :
    allowance n θ ^ 2 = boundSq r n (sqMass θ) := by
  rw [allowance,div_pow,h.norm_sq ht,boundSq]

theorem Family.allowance_pos (h : Family r n) (ht : Probability θ) :
    0 < allowance n θ :=
  div_pos (div_pos (by norm_num) (len_pos n)) (h.norm_pos ht)

theorem Family.allowance_mul (h : Family r n) (ht : Probability θ) :
    allowance n θ * firstNorm n θ = 2/n := by
  rw [allowance,div_mul_cancel₀ _ (h.norm_pos ht).ne']

theorem Family.bound_mono (h : Family r n) (ht : Probability θ) :
    allowance n θ ≤ allowance n (uniform r) := by
  have he : firstSq r n (sqMass (uniform r)) ≤ firstSq r n (sqMass θ) := by
    rw [h.equation_F13,h.equation_F13,uniform_sq]
    linarith only [mul_le_mul_of_nonneg_left ht.lower
      (div_nonneg (by norm_num : (0:ℝ) ≤ 6) (len_pos n).le)]
  exact div_le_div_of_nonneg_left (by positivity) (h.norm_pos (uniform_prob r))
    (Real.sqrt_le_sqrt he)

theorem shape7 : Family 4 7 := by norm_num [Family]

theorem constants7 (a : Fin 4) :
    rowBound 7 = 12/7 ∧ greenEnergy 7 = 20/7 ∧
    firstNorm 7 (uniform 4) ^ 2 = 2923/147 ∧ firstNorm 7 (atom a) ^ 2 = 6035/294 ∧
    allowance 7 (uniform 4) ^ 2 = 12/2923 ∧ allowance 7 (atom a) ^ 2 = 24/6035 := by
  rw [shape7.norm_sq (uniform_prob 4),shape7.norm_sq (atom_prob a),
    shape7.allowance_sq (uniform_prob 4),shape7.allowance_sq (atom_prob a),uniform_sq,atom_sq]
  norm_num [boundSq,firstSq,sqRadius,rowSquare,sqSum,rowBound,absSum,diagGreen,greenEnergy]

theorem shape9 : Family 3 9 := by norm_num [Family]

theorem constants9 (a : Fin 3) :
    rowBound 9 = 8/3 ∧ greenEnergy 9 = 164/27 ∧
    firstNorm 9 (uniform 3) ^ 2 = 12947/486 ∧ firstNorm 9 (atom a) ^ 2 = 13163/486 ∧
    allowance 9 (uniform 3) ^ 2 = 24/12947 ∧ allowance 9 (atom a) ^ 2 = 24/13163 := by
  rw [shape9.norm_sq (uniform_prob 3),shape9.norm_sq (atom_prob a),
    shape9.allowance_sq (uniform_prob 3),shape9.allowance_sq (atom_prob a),uniform_sq,atom_sq]
  norm_num [boundSq,firstSq,sqRadius,rowSquare,sqSum,rowBound,absSum,diagGreen,greenEnergy]

theorem shape25 : Family 1 25 := by norm_num [Family]

theorem constants25 (a : Fin 1) :
    rowBound 25 = 504/25 ∧ greenEnergy 25 = 16276/125 ∧
    firstNorm 25 (uniform 1) ^ 2 = 519467/3750 ∧ firstNorm 25 (atom a) ^ 2 = 519467/3750 ∧
    allowance 25 (uniform 1) ^ 2 = 24/519467 ∧ allowance 25 (atom a) ^ 2 = 24/519467 := by
  rw [shape25.norm_sq (uniform_prob 1),shape25.norm_sq (atom_prob a),
    shape25.allowance_sq (uniform_prob 1),shape25.allowance_sq (atom_prob a),uniform_sq,atom_sq]
  norm_num [boundSq,firstSq,sqRadius,rowSquare,sqSum,rowBound,absSum,diagGreen,greenEnergy]

theorem Family.allowance_small (h : Family r n) (ht : Probability θ) :
    (10001/10000:ℝ) * allowance n θ < 0.071 := by
  have he := mul_le_mul_of_nonneg_left (h.bound_mono ht) (show (0:ℝ) ≤ 10001/10000 by norm_num)
  apply lt_of_le_of_lt he
  by_contra! hx
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.071) hx 2
  rw [mul_pow,h.allowance_sq (uniform_prob _),uniform_sq] at hs
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [boundSq,firstSq,sqRadius,rowSquare,sqSum,diagGreen] at hs

end
end Leech24.ExteriorBounds
