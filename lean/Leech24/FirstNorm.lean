import Leech24.FirstLabel

/-!
# The exact first-shell norm for every choice of cycle weights, formula (F13)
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

def firstSq (r n : ℕ) (w : ℝ) :=
  sqRadius n 1 ^ 2 + 6 * (w/n + r * rowSquare n) - sqRadius n 1 -
    2 * ((1/(n:ℝ))^2 + (1/(n:ℝ) - r*diagGreen n)*(1-2/n)) -
    (sqRadius n 1 - 2)^2/24

def firstNorm (n : ℕ) (θ : Fin r → ℝ) := sqrt (firstSq r n (sqMass θ))
def greenEnergy (n : ℕ) := 6 * rowSquare n - diagGreen n

theorem Family.first_norm_sq (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hx : Level H x 1) : q (gapTensor H x θ) = firstSq r n (sqMass θ) := by
  rw [h.gap_sq hg ht,hx.2,h.first_energy hx,h.first_eval hx ht,firstSq]

theorem Family.first_norm (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hx : Level H x 1) : ‖gapTensor H x θ‖ = firstNorm n θ := by
  rw [firstNorm,← h.first_norm_sq hg ht hx,q,Real.sqrt_sq (norm_nonneg _)]

theorem Family.diagonal (h : Family r n) : r * diagGreen n = sqRadius n 1 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [diagGreen,sqRadius]

theorem Family.equation_F13 (h : Family r n) (w : ℝ) :
    firstSq r n w = sqRadius n 1 ^ 2 + r * greenEnergy n + (6/n)*w +
      2*sqRadius n 1*(1-2/n) - 2*((n:ℝ)-1)/n^2 - (2/n)^2/24 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [firstSq,sqRadius,greenEnergy,diagGreen] <;> ring

def uniform (r : ℕ) (_ : Fin r) : ℝ := 1/(r:ℝ)
def atom (a : Fin r) (b : Fin r) : ℝ := if b=a then 1 else 0

theorem uniform_prob (r : ℕ) [NeZero r] : Probability (uniform r) := by
  constructor
  · intro a
    exact div_nonneg zero_le_one (len_pos _).le
  simp only [uniform,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (len_pos r).ne']

theorem uniform_sq (r : ℕ) [NeZero r] : sqMass (uniform r) = 1 / (r:ℝ) := by
  simp only [sqMass,uniform,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hr := (len_pos r).ne'
  field_simp

omit [NeZero r] in
theorem atom_prob (a : Fin r) : Probability (atom a) := by
  exact ⟨fun b => by unfold atom; split <;> norm_num,by simp [atom]⟩

omit [NeZero r] in
theorem atom_sq (a : Fin r) : sqMass (atom a) = 1 := by simp [sqMass,atom,ite_pow]

end
end Leech24.ExteriorBounds
