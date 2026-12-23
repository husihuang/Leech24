import Leech24.Equation25

/-!
# The centered Frobenius estimate in the isotropic bound
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}

variable {P : Space →ₗ[ℝ] Space}

theorem F_shift (a f x : ℝ) :
    F a f x = F a f 1 + (2+2*f*(f-2*pi)/a^2)*(x-1) + (1+f^2/a^2)*(x-1)^2 := by
  unfold F
  ring

theorem mean_exact (hg : Diagonalizes P b r) (a f : ℝ) :
    (∑ i, F a f (r i)) =
      24*F a f (1+traceH P/24)+(1+f^2/a^2)*q (traceFree P) := by
  simp only [F_shift a f (r _),Finset.sum_add_distrib,← Finset.mul_sum,hg.trace,hg.frob,
    Finset.sum_const,Finset.card_univ,show Fintype.card Ax = 24 by simp [Ax],nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [F_shift a f (1+traceH P/24),traceFree_norm]
  ring

def meanCap (a f t : ℝ) := F a f (1+t/24) + (1+f^2/a^2)*(546/1000)/24

theorem mean_bound (hg : Diagonalizes P b r) (a f : ℝ) (h : q (traceFree P) ≤ 546/1000) :
    (∑ i, F a f (r i)) ≤ 24 * meanCap a f (traceH P) := by
  rw [mean_exact hg,meanCap]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+f^2/a^2 by positivity)]

end
end Leech24.Intermediate
