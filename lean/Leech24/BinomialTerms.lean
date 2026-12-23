import Leech24.BarycentricLaw
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Derivative of the normalized binomial terms
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real MeasureTheory Set
variable {x y : ℝ} {p b : ℚ} {n : ℕ}

def coef (p : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => coef p n*(p+n)/(n+1)

theorem coef_next (p : ℚ) (n : ℕ) :
    ((n:ℝ)+1)*coef p (n+1) = (coef p n:ℝ)*((p:ℝ)+n) := by
  rw [coef]
  push_cast
  field_simp

theorem coef_nonneg (hp : 0 ≤ p) (n : ℕ) : 0 ≤ (coef p n:ℝ) := by
  induction n with
  | zero => norm_num [coef]
  | succ n ih =>
    rw [coef,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_add]
    have : 0 ≤ (p:ℝ) := by exact_mod_cast hp
    positivity

def trail (p : ℚ) (n : ℕ) (x : ℝ) := (coef p (n+1):ℝ)*x^(n+1)

def trunc (p : ℚ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => trunc p n x + trail p n x

def poly (p : ℚ) (n : ℕ) (m x : ℝ) := trunc p n x + m*trail p n x

theorem weight_diff (p : ℚ) (hx : x < 1) :
    HasDerivAt (fun y => (1-y)^(p:ℝ)) (-(p:ℝ)*(1-x)^((p:ℝ)-1)) x := by
  simpa using (((hasDerivAt_id' x).const_sub 1).rpow_const
    (p := (p:ℝ)) (Or.inl (sub_pos.mpr hx).ne'))

theorem term_diff (p : ℚ) (n : ℕ) (hx : x < 1) :
    HasDerivAt (fun y => (1-y)^(p:ℝ)*trail p n y)
      ((1-x)^((p:ℝ)-1)*(coef p (n+1):ℝ)*x^n*
        ((n+1:ℝ) - ((p:ℝ)+n+1)*x)) x := by
  have ht := (weight_diff p hx).mul
    ((hasDerivAt_pow (n+1) x).const_mul (coef p (n+1):ℝ))
  have he : (1-x)^(p:ℝ) = (1-x)^((p:ℝ)-1)*(1-x) := by
    rw [rpow_sub_one (sub_pos.mpr hx).ne',div_mul_cancel₀ _ (sub_pos.mpr hx).ne']
  convert ht using 1
  rw [he,Nat.add_sub_cancel,Nat.cast_add_one]
  ring

end
end Leech24.Dirichlet
