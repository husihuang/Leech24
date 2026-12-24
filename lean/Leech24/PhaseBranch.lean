import Leech24.RealDual
import Leech24.IntegralGrid

/-!
# Appendix I.3. The determinant factor and the sign of its principal square root
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

def eigen (j : Fin 3) : ℝ := (7+j.val)/8
def triple : Fin 8 × Fin 3 ≃ Ax := finProdFinEquiv
def diagonal (i : Ax) := eigen (triple.symm i).2
def Z := Gaussian.spectrum pi (7*pi/4) diagonal

def factor (x : ℝ) := (x:ℂ) + I*(2-7*(x:ℂ)/4)
def w := (∏ j : Fin 3, factor (eigen j)) ^ 4

theorem diagonal_pos (i : Ax) : 0 < diagonal i := by unfold diagonal eigen;positivity
theorem positive : good Z := good_spectrum Real.pi_pos _ diagonal_pos

theorem single (a : Fin 8 × Fin 3) : Z (triple a) = (pi:ℂ) * factor (eigen a.2) := by
  unfold Z Gaussian.spectrum diagonal factor
  rw [Equiv.symm_apply_apply]
  push_cast
  ring

theorem exact_factor : rootDet Z = (pi:ℂ)^12 * w := by
  rw [rootDet,← Equiv.prod_comp triple,Fintype.prod_prod_type]
  simp only [single,prod_const,card_univ,Fintype.card_fin]
  rw [show 8 = 2*4 by decide,pow_mul,← Finset.prod_pow]
  simp only [root_square,Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,w]
  ring

theorem triple_value :
    (∏ j : Fin 3, factor (eigen j)) =
      ((27232:ℂ) + 26120*I)/32768 := by
  simp [Fin.prod_univ_succ,eigen,factor]
  ring_nf
  simp [Complex.I_sq,Complex.I_pow_three]
  ring

theorem value :
    w.re = -493230006420319/281474976710656 ∧
    w.im = 2575658398365/17592186044416 := by
  rw [w,triple_value]
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  simp only [sq]
  norm_num [Complex.div_re,Complex.div_im,
    Complex.mul_re,Complex.mul_im,Complex.normSq_apply]

theorem wrong_branch :
    w.re < -1 ∧
    (∏ i, Z i)^(1/2:ℂ) = -rootDet Z ∧
    (∏ i, Z i)^(1/2:ℂ) ≠ rootDet Z := by
  have h₁ : w.re < -1 := by rw [value.1];norm_num
  have h₂ : 0 < (-rootDet Z).re := by
    rw [exact_factor,Complex.neg_re,← Complex.ofReal_pow,Complex.re_ofReal_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos Real.pi_pos _) (by linarith))
  have he : (∏ i, Z i)^(1/2:ℂ) = -rootDet Z := by
    rw [one_div,← rootDet_sq,← neg_sq (rootDet Z)]
    exact Complex.sq_cpow_two_inv h₂
  refine ⟨h₁,he,fun h => ?_⟩
  have hx := congrArg Complex.re (he.symm.trans h)
  rw [Complex.neg_re] at hx h₂
  linarith only [hx,h₂]

end
end Leech24.PhaseTest
