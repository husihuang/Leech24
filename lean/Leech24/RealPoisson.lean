import Leech24.RealSeries

/-!
# Poisson summation for a positive diagonal form on the dual lattice
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}


theorem real_factor (hz : ∀ i, 0 < z i) :
    ‖prefactor (realCoeffs z)‖ = pi^12 / sqrt (∏ i, z i) := by
  have hg : good (realCoeffs z) := hz
  have he : ‖rootDet (realCoeffs z)‖^2 = ∏ i, z i := by
    rw [rootDet_norm_sq]
    exact Finset.prod_congr rfl fun i _ => by
      rw [realCoeffs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hz i)]
  rw [prefactor_even (n := 12) hg (by simp [Ax]),norm_div,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,← he,Real.sqrt_sq (norm_nonneg _)]

theorem real_transform (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : OrthonormalBasis Ax ℝ Space) (hz : ∀ i, 0 < z i) :
    thetaForm b z (recip L) =
      ZLattice.covolume L * (pi^12 / sqrt (∏ i, z i)) *
      thetaForm b (fun i => pi^2 / z i) L := by
  obtain ⟨A,hA,hv⟩ := matrix_of_lattice b L
  obtain ⟨K,hK⟩ := paired_exists A
  have hg : good (realCoeffs z) := hz
  have hd : Gaussian.dual (realCoeffs z) = realCoeffs (fun i => pi^2/z i) := by
    ext1 i
    simp [Gaussian.dual,realCoeffs]
  have hh := (hA.dual hK).gaussian hg 0 0
  rw [hA.double_dual,hK.volume,hv] at hh
  simp only [wave, map_zero, zero_dotProduct, inner_zero_right, phase_zero, one_mul, hd, sub_zero, add_zero,
    gauss_real, Complex.ofReal_inv, inv_inv] at hh
  have ht := hh.tsum_eq
  rw [tsum_mul_left,← Complex.ofReal_tsum,← Complex.ofReal_tsum] at ht
  have hx := congrArg norm ht.symm
  simp only [norm_mul,real_factor hz,Complex.norm_real,Real.norm_eq_abs] at hx
  rw [show (recip L : Set Space) = dualSet L from (dual_realization L).choose_spec.1]
  change |thetaForm b z (dualSet L)| =
    |ZLattice.covolume L| * _ * |thetaForm b (fun i => pi^2/z i) L| at hx
  rw [abs_of_nonneg (theta_nonneg _ _ _),abs_of_pos (ZLattice.covolume_pos _ _),
    abs_of_nonneg (theta_nonneg _ _ _)] at hx
  exact hx

end
end Leech24.Intermediate
