import Leech24.FiniteDifferences

/-!
# A finite rational formula for the two bounding integrals
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real MeasureTheory Set
variable {x y : ℝ} {p b : ℚ} {n : ℕ}

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def summand (d : ℕ) (p b : ℚ) (j : ℕ) := coef p j*(b^j*differences d j 0)

def subtotal (d : ℕ) (p b : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => subtotal d p b n + summand d p b (n+1)

def numeric (d : ℕ) (p b : ℚ) (n : ℕ) (k : ℚ) :=
  subtotal d p b n + k*summand d p b (n+1)

theorem trail_int (p b : ℚ) (n : ℕ) :
    Integrable (fun v => trail p n (argument b v)) (law ι) :=
  (argument_int b (n+1)).const_mul _

theorem trunc_int (p b : ℚ) (n : ℕ) :
    Integrable (fun v => trunc p n (argument b v)) (law ι) := by
  induction n with
  | zero => exact integrable_const _
  | succ n ih => exact ih.add (trail_int p b n)

theorem poly_int (p b : ℚ) (n : ℕ) (k : ℝ) :
    Integrable (fun v => poly p n k (argument b v)) (law ι) :=
  (trunc_int p b n).add ((trail_int p b n).const_mul k)

theorem trail_integral (p b : ℚ) (n : ℕ) :
    ∫ v, trail p n (argument b v) ∂law ι = (summand (Fintype.card ι) p b (n+1):ℝ) := by
  simp only [trail,integral_const_mul,integral_arg,summand,Rat.cast_mul]

theorem trunc_integral (p b : ℚ) (n : ℕ) :
    ∫ v, trunc p n (argument b v) ∂law ι = (subtotal (Fintype.card ι) p b n:ℝ) := by
  induction n with
  | zero => simp [trunc,subtotal]
  | succ n ih =>
    simp only [trunc,integral_add (trunc_int p b n) (trail_int p b n),trail_integral,
      ih,subtotal,Rat.cast_add]

theorem poly_integral (p b : ℚ) (n : ℕ) (k : ℚ) :
    ∫ v, poly p n k (argument b v) ∂law ι = (numeric (Fintype.card ι) p b n k:ℝ) := by
  simp only [poly,integral_add (trunc_int p b n) ((trail_int p b n).const_mul (k:ℝ)),
    integral_const_mul,trunc_integral,trail_integral,numeric,Rat.cast_add,Rat.cast_mul]

end
end Leech24.Dirichlet
