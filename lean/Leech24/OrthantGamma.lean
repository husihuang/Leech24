import Leech24.SimplexData
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product exponential moments on the positive orthant
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} {s : Finset ι} {m : ι → ℕ}

theorem gamma_pow (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ in Ioi 0, x^n * exp (-(a*x)) = (1/a)^(n+1)*(n.factorial:ℝ) := by
  have hh := integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (n:ℝ)+1 by positivity) ha
  rw [add_sub_cancel_right,Gamma_nat_eq_factorial,← Nat.cast_add_one,rpow_natCast] at hh
  simpa only [rpow_natCast] using hh

def weight (n : ℕ) := (Ioi 0).indicator (fun x : ℝ => x^n*exp (-x))

theorem weight_integral (n : ℕ) : ∫ x, weight n x = (n.factorial:ℝ) := by
  unfold weight
  rw [integral_indicator measurableSet_Ioi]
  simpa using gamma_pow n one_pos

def raise (m : ι → ℕ) (i : ι) (k : ℕ) : ι → ℕ := fun j => m j + if j = i then k else 0

omit [Fintype ι] in
theorem raise_comm (m : ι → ℕ) (i j : ι) (k l : ℕ) :
    raise (raise m i k) j l = raise (raise m j l) i k := by
  ext
  simp only [raise]; omega

omit [Fintype ι] in
theorem raise_add (m : ι → ℕ) (i : ι) (k l : ℕ) :
    raise (raise m i k) i l = raise m i (k+l) := by
  ext
  simp only [raise]; split <;> omega

def kernel (m : ι → ℕ) (x : ι → ℝ) := ∏ i, weight (m i) (x i)

omit [DecidableEq ι] in
theorem kernel_integral (m : ι → ℕ) :
    ∫ x, kernel m x = ∏ i, ((m i).factorial:ℝ) := by
  unfold kernel
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ)
    (fun i => weight (m i))]
  simp only [weight_integral]

omit [DecidableEq ι] in
theorem kernel_int (m : ι → ℕ) : Integrable (kernel m) := by
  by_contra h
  have hn : 0 < ∏ i, ((m i).factorial:ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [← kernel_integral,integral_undef h] at hn
  exact lt_irrefl _ hn

theorem kernel_raise (m : ι → ℕ) (i : ι) (k : ℕ) (x : ι → ℝ) :
    kernel (raise m i k) x = x i ^ k * kernel m x := by
  have hw (j : ι) : weight (raise m i k j) (x j) =
      (if j = i then x i^k else 1)*weight (m j) (x j) := by
    by_cases h : j = i
    · subst j
      by_cases hp : 0 < x i <;> simp [weight,raise,hp,pow_add]
      ring
    simp [raise,h]
  simp only [kernel,hw,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]

end
end Leech24.Dirichlet
