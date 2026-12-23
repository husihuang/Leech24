import Leech24.BinomialDerivative

/-!
# A uniform upper remainder from a single additional term
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real MeasureTheory Set
variable {x y : ℝ} {p b : ℚ} {n : ℕ}

def permitted (p : ℚ) (n : ℕ) := 0 ≤ p ∧ 6*(p+n+1)*(2/3) ≤ 5*(n+1)
instance (p : ℚ) (n : ℕ) : Decidable (permitted p n) := by unfold permitted; infer_instance

theorem poly_bounds (h : permitted p n) (hl : 0 ≤ x) (hu : x ≤ 2/3) :
    poly p n 0 x ≤ (1-x)^(-(p:ℝ)) ∧ (1-x)^(-(p:ℝ)) ≤ poly p n 6 x := by
  have hx : 0 < 1-x := by linarith
  have hx' (y) (hy : y ∈ Icc (0:ℝ) x) : y < 1 := hy.2.trans_lt (by linarith)
  have hp : 0 ≤ (p:ℝ) := by exact_mod_cast h.1
  have hs (y) (hy : y ∈ Icc (0:ℝ) x) :
      0 ≤ (1-y)^((p:ℝ)-1)*(coef p (n+1):ℝ)*y^n :=
    mul_nonneg (mul_nonneg (rpow_nonneg (sub_pos.mpr (hx' y hy)).le _)
      (coef_nonneg h.1 _)) (pow_nonneg hy.1 _)
  let g := fun m y : ℝ => (1-y)^(p:ℝ)*poly p n m y
  have hd (m y : ℝ) (hy : y ∈ Icc (0:ℝ) x) := poly_diff p n m (hx' y hy)
  have he (m : ℝ) : g m 0 = 1 := by simp [g,poly_zero]
  have hg : AntitoneOn (g 0) (Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y hy => (hd 0 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd 0 y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have hi := interior_subset hy
    rw [(hd 0 y hi).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (hs y hi) (by unfold derivFactor; simp; linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hf : MonotoneOn (g 6) (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hd 6 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd 6 y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have hi := interior_subset hy
    rw [(hd 6 y hi).deriv]
    apply mul_nonneg (hs y hi)
    have hc : 6*((p:ℝ)+n+1)*(2/3) ≤ 5*(n+1) := by simpa using (Rat.cast_le (K := ℝ)).mpr h.2
    unfold derivFactor
    linarith only [hc,mul_le_mul_of_nonneg_left (hi.2.trans hu)
      (by positivity : 0 ≤ 6*((p:ℝ)+n+1))]
  have h₁ := hg ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl
  have h₂ := hf ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl
  rw [he] at h₁ h₂
  rw [rpow_neg hx.le,← one_div,le_div_iff₀' (rpow_pos_of_pos hx _),
    div_le_iff₀' (rpow_pos_of_pos hx _)]
  exact ⟨h₁,h₂⟩

end
end Leech24.Dirichlet
