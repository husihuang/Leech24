import Leech24.StretchDerivative

/-!
# Poisson transformation of the weighted theta series of weight fourteen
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

def term (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (w : ℂ) (v : Space) : ℂ :=
  (diagQ (ofONB B) d v : ℂ) * Complex.exp (-((pi:ℂ)*w)*q v)

def weighted (L : Submodule ℤ Space) (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (w : ℂ) :=
  ∑' v : L, term B d w v.val

theorem derivative_term (w : ℂ) (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (v : Space) :
    datom w B d 0 v = -((pi:ℂ)*w)*term B d w v := by
  rw [datom,dell_zero,atom,ell_zero,term]
  ring

theorem weighted_summable (h : Unimodular L) (hw : 0 < w.re)
    (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) :
    Summable fun v : L => term B d w v.val := by
  obtain ⟨f,hf,ht⟩ := bound_deriv h hw B d
  have h₀ : (0:ℝ) ∈ Set.Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hd : Summable fun v : L => datom w B d 0 v.val :=
    hf.of_norm_bounded (fun v => ht v 0 h₀)
  have hn : -((pi:ℂ)*w) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (nz hw))
  simpa only [derivative_term,inv_mul_cancel_left₀ hn] using hd.mul_left (-((pi:ℂ)*w))⁻¹

theorem theta_deriv (h : Unimodular L) (hw : 0 < w.re)
    (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) :
    HasDerivAt (series L w B d) (-((pi:ℂ)*w)*weighted L B d w) 0 := by
  obtain ⟨f,hf,ht⟩ := bound_deriv h hw B d
  have h₀ : (0:ℝ) ∈ Set.Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hg := hasDerivAt_tsum_of_isPreconnected
    (g := fun v : L => fun t => atom w B d t v.val)
    (g' := fun v : L => fun t => datom w B d t v.val)
    hf isOpen_Ioo isPreconnected_Ioo (fun v s _ => atom_deriv _ _ _ _ s)
    ht h₀ (atom_summable h hw B d 0) h₀
  simp only [derivative_term,tsum_mul_left] at hg
  exact hg

theorem transform (h : Unimodular L) (hw : 0 < w.re)
    (B : OrthonormalBasis Ax ℝ Space) (hd : ∑ i, d i = 0) :
    weighted L B d w = -(w^14)⁻¹ * weighted L B d w⁻¹ := by
  have hn := nz hw
  have hπ : (pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs := theta_deriv h hw B d
  have hd' := theta_deriv h (inv_re_pos hw) B d
  have hh := ((show HasDerivAt (series L w⁻¹ B d) (-((pi:ℂ)*w⁻¹)*weighted L B d w⁻¹)
    (-(0:ℝ)) by rwa [neg_zero]).scomp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg).const_mul (w^12)⁻¹
  rw [show (series L w B d) = _ from funext (poisson h hw B hd)] at hs
  have he := hs.unique hh
  simp only [neg_smul,one_smul] at he
  apply mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hπ hn))
  rw [he]
  field_simp

theorem theta_one (h : Unimodular L) (B : OrthonormalBasis Ax ℝ Space)
    (hd : ∑ i, d i = 0) : weighted L B d 1 = 0 := by
  have hh := transform h (w := 1) (by simp) B hd
  simp only [one_pow,inv_one,neg_mul,one_mul] at hh
  exact (mul_eq_zero.mp ((two_mul (weighted L B d 1)).trans
    (eq_neg_iff_add_eq_zero.mp hh))).resolve_left two_ne_zero

end
end Leech24.HarmonicTheta
