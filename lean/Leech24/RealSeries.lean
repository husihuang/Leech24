import Leech24.Equation23

/-!
# Positive Gaussian series on actual Euclidean lattices
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}


def thetaForm (b : OrthonormalBasis Ax ℝ Space) (z : Ax → ℝ) (S : Set Space) :=
  ∑' u : S, Real.exp (-diagQ (ofONB b) z u.val)

def thetaReal (S : Set Space) (a : ℝ) := ∑' u : S, Real.exp (-a*q u.val)

theorem theta_nonneg (b : OrthonormalBasis Ax ℝ Space) (z : Ax → ℝ) (S : Set Space) :
    0 ≤ thetaForm b z S := tsum_nonneg fun _ => (Real.exp_pos _).le

theorem real_nonneg (S : Set Space) (a : ℝ) :
    0 ≤ thetaReal S a := tsum_nonneg fun _ => (Real.exp_pos _).le

theorem theta_const (b : OrthonormalBasis Ax ℝ Space) (S : Set Space) (a : ℝ) :
    thetaForm b (fun _ => a) S = thetaReal S a := by
  refine tsum_congr fun u => ?_
  rw [diagQ,← Finset.mul_sum,← Coordinates.q_eq,neg_mul]

theorem sum_form {S : Set Space} {A : Change Ax} (he : (ofONB b).Enumerates A S)
    (hz : ∀ i, 0 < z i) :
    Summable fun u : S => Real.exp (-diagQ (ofONB b) z u.val) := by
  have h : good (realCoeffs z) := hz
  have hs := he.summable h 0
  simp only [sub_zero,gauss_real] at hs
  exact Complex.summable_ofReal.mp hs

variable (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]

theorem lattice_form (b : OrthonormalBasis Ax ℝ Space) (hz : ∀ i, 0 < z i) :
    Summable fun u : L => Real.exp (-diagQ (ofONB b) z u.val) := by
  obtain ⟨A,hA,_⟩ := matrix_of_lattice b L
  exact sum_form hA hz

theorem theta_mono (b : OrthonormalBasis Ax ℝ Space) (hr : ∀ i, 0 < r i)
    (hz : ∀ i, r i ≤ z i) :
    thetaForm b z L ≤ thetaForm b r L := by
  refine Summable.tsum_le_tsum (fun u => ?_) (lattice_form L b fun i => (hr i).trans_le (hz i))
    (lattice_form L b hr)
  rw [Real.exp_le_exp,neg_le_neg_iff]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i) (sq_nonneg _)

end
end Leech24.Intermediate
