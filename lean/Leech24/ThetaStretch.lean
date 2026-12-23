import Leech24.BalancedStretch

/-!
# The weight-twelve Poisson identity under volume-preserving diagonal stretches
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

def series (L : Submodule ℤ Space) (w : ℂ) (B : OrthonormalBasis Ax ℝ Space)
    (d : Ax → ℝ) (t : ℝ) := ∑' v : L, atom w B d t v.val

theorem norm_atom (w : ℂ) (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ)
    (t : ℝ) (x : Space) :
    ‖atom w B d t x‖ = Real.exp (-(pi*w.re) * ell B d t x) := by
  rw [atom,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.ofReal_re,Complex.neg_re,Complex.re_ofReal_mul]

theorem atom_summable (h : Unimodular L) (hw : 0 < w.re) (B : OrthonormalBasis Ax ℝ Space)
    (d : Ax → ℝ) (t : ℝ) : Summable fun v : L => atom w B d t v.val := by
  letI := h.discrete
  letI := h.full
  obtain ⟨A,he,_⟩ := matrix_of_lattice B L
  simpa only [atom_eq,sub_zero] using he.summable (widths_good hw d t) 0

theorem decay (h : Unimodular L) {a : ℝ} (ha : 0 < a) :
    Summable fun v : L => Real.exp (-a * q v.val) := by
  let w : ℂ := ((a/pi:ℝ):ℂ)
  have hw : 0 < w.re := div_pos ha Real.pi_pos
  have ht : pi*w.re = a := by
    rw [show w.re = a/pi by rfl,mul_div_cancel₀ _ Real.pi_ne_zero]
  simpa only [norm_atom,ell_zero,ht] using
    (atom_summable h hw (EuclideanSpace.basisFun Ax ℝ) 0 0).norm

theorem poisson (h : Unimodular L) (hw : 0 < w.re) (B : OrthonormalBasis Ax ℝ Space)
    (hd : ∑ i, d i = 0) (t : ℝ) :
    series L w B d t = (w^12)⁻¹ * series L w⁻¹ B d (-t) := by
  letI := h.discrete
  letI := h.full
  obtain ⟨A,he,hA⟩ := matrix_of_lattice B L
  have hh := he.gaussian (widths_good hw d t) 0 0
  rw [even_unimodular L h.even h.volume,hA,h.volume,dual_widths hw,stretch_factor hw hd] at hh
  simp only [Complex.ofReal_one,inv_one,one_mul,inner_zero_right,phase_zero,sub_zero,
    add_zero,wave,map_zero,zero_dotProduct] at hh
  simp only [series,atom_eq]
  have heq := hh.tsum_eq.symm
  rw [tsum_mul_left] at heq
  exact heq

end
end Leech24.HarmonicTheta
