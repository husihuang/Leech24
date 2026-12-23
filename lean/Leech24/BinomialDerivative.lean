import Leech24.BinomialTerms

/-!
# Cancellation of the derivatives in a binomial truncation
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real MeasureTheory Set
variable {x y : ℝ} {p b : ℚ} {n : ℕ}

theorem trunc_diff (p : ℚ) (n : ℕ) (hx : x < 1) :
    HasDerivAt (fun y => (1-y)^(p:ℝ)*trunc p n y)
      ((1-x)^((p:ℝ)-1)*(coef p (n+1):ℝ)*x^n*(-((n:ℝ)+1))) x := by
  induction n with
  | zero =>
    convert weight_diff p hx using 1
    · ext; simp [trunc]
    · simp [coef]; ring
  | succ n ih =>
    convert ih.add (term_diff p n hx) using 1
    · ext; simp only [trunc,mul_add,Pi.add_apply]
    · rw [Nat.cast_add_one]
      have he := coef_next p (n+1)
      rw [Nat.cast_add_one] at he
      linear_combination -((1-x)^((p:ℝ)-1)*x^(n+1))*he

def derivFactor (p : ℚ) (n : ℕ) (m x : ℝ) :=
  (m-1)*((n:ℝ)+1) - m*((p:ℝ)+n+1)*x

theorem poly_diff (p : ℚ) (n : ℕ) (m : ℝ) (hx : x < 1) :
    HasDerivAt (fun y => (1-y)^(p:ℝ)*poly p n m y)
      ((1-x)^((p:ℝ)-1)*(coef p (n+1):ℝ)*x^n*derivFactor p n m x) x := by
  convert (trunc_diff p n hx).add ((term_diff p n hx).const_mul m) using 1
  · ext z; simp only [poly,Pi.add_apply]; ring
  · unfold derivFactor; ring

theorem poly_zero (p : ℚ) (n : ℕ) (m : ℝ) : poly p n m 0 = 1 := by
  have he : trunc p n 0 = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [trunc,ih,trail]
  simp [poly,he,trail]

end
end Leech24.Dirichlet
