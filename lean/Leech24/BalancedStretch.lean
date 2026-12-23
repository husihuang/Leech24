import Leech24.NeighborVolume
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Trace-free stretches of a complex Gaussian in an orthonormal basis
-/
namespace Leech24.HarmonicTheta
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Gaussian Coordinates Cover
open Real (pi)
open Complex (I)

variable {L : Submodule ℤ Space} {w : ℂ} {d : Ax → ℝ}
  {B : OrthonormalBasis Ax ℝ Space} {t : ℝ} {x : Space}

def strain (d : Ax → ℝ) (t : ℝ) (i : Ax) := Real.exp (t*d i)

def widths (w : ℂ) (d : Ax → ℝ) (t : ℝ) (i : Ax) :=
  (strain d t i : ℂ) * ((pi:ℂ)*w)

theorem nz (hw : 0 < w.re) : w ≠ 0 := by intro he; simp [he] at hw

theorem inv_re_pos (hw : 0 < w.re) : 0 < w⁻¹.re := by
  rw [Complex.inv_re]; exact div_pos hw (Complex.normSq_pos.mpr (nz hw))

theorem widths_good (hw : 0 < w.re) (d : Ax → ℝ) (t : ℝ) : good (widths w d t) := by
  intro i
  rw [widths,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  exact mul_pos (Real.exp_pos _) (mul_pos Real.pi_pos hw)

theorem dual_widths (hw : 0 < w.re) (d : Ax → ℝ) (t : ℝ) :
    dual (widths w d t) = widths w⁻¹ d (-t) := by
  funext i
  have h₁ : (pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h₂ := nz hw
  have h₃ : (Real.exp (t*d i):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [dual,widths,widths,strain,strain,neg_mul,Real.exp_neg,Complex.ofReal_inv]
  field_simp

theorem square_root_scaling {a : ℝ} (ha : 0 < a) (hw : w ≠ 0) :
    ((a:ℂ)*w) ^ (1/2:ℂ) = Complex.exp ((Real.log a:ℂ)*(1/2)) * (w ^ (1/2:ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hw),
    Complex.cpow_def_of_ne_zero hw,Complex.log_ofReal_mul ha hw,add_mul,Complex.exp_add]

theorem stretch_factor (hw : 0 < w.re) (hd : ∑ i, d i = 0) (t : ℝ) :
    prefactor (widths w d t) = (w^12)⁻¹ := by
  have hπ : (pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn := mul_ne_zero hπ (nz hw)
  have hh : rootDet (widths w d t) = ((pi:ℂ)*w)^12 := by
    simp only [rootDet,widths,strain,square_root_scaling (Real.exp_pos _) hn,Real.log_exp,
      Finset.prod_mul_distrib,← Complex.exp_sum,← Finset.sum_mul,← Complex.ofReal_sum,
      ← Finset.mul_sum,hd,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
      Finset.prod_const,Finset.card_univ]
    rw [show Fintype.card Ax = 2*12 by simp [Ax],pow_mul,root_square]
  rw [prefactor_even (widths_good hw d t) (n := 12) (by simp [Ax]),hh,mul_pow]
  have := nz hw
  field_simp

def ell (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (t : ℝ) (x : Space) :=
  diagQ (ofONB B) (strain d t) x

def atom (w : ℂ) (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (t : ℝ) (x : Space) :=
  Complex.exp (-((pi:ℂ)*w) * (ell B d t x:ℂ))

theorem atom_eq (w : ℂ) (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (t : ℝ) (x : Space) :
    atom w B d t x = gauss (widths w d t) ((ofONB B).coord x) := by
  unfold atom ell diagQ gauss
  rw [Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  unfold widths
  push_cast; ring

theorem ell_zero (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (x : Space) :
    ell B d 0 x = q x := by
  simp only [ell,diagQ,strain,zero_mul,Real.exp_zero,one_mul,(ofONB B).q_eq]

end
end Leech24.HarmonicTheta
