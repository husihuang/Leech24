import Leech24.ThetaStretch

/-!
# A uniform summable bound for the differentiated theta series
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

def dell (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (t : ℝ) (x : Space) :=
  ∑ i, strain d t i * d i * ((ofONB B).coord x i)^2

def datom (w : ℂ) (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (t : ℝ) (x : Space) :=
  atom w B d t x * (-((pi:ℂ)*w) * (dell B d t x:ℂ))

theorem dell_zero (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (x : Space) :
    dell B d 0 x = diagQ (ofONB B) d x := by simp [dell,strain,diagQ]

theorem ell_deriv (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (x : Space) (t : ℝ) :
    HasDerivAt (fun s => ell B d s x) (dell B d t x) t := by
  unfold ell diagQ dell
  apply HasDerivAt.fun_sum
  intro i _
  have h₀ : HasDerivAt (fun s => s*d i) (d i) t := by
    simpa using (hasDerivAt_id' t).mul_const (d i)
  exact h₀.exp.mul_const _

theorem atom_deriv (w : ℂ) (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ)
    (x : Space) (t : ℝ) : HasDerivAt (fun s => atom w B d s x) (datom w B d t x) t :=
  ((ell_deriv B d x t).ofReal_comp.const_mul (-((pi:ℂ)*w))).cexp

theorem ell_lower (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ)
    (ht : t ∈ Set.Ioo (-1:ℝ) 1) (x : Space) :
    Real.exp (-‖d‖) * q x ≤ ell B d t x := by
  rw [(ofONB B).q_eq,Finset.mul_sum,ell,diagQ]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [strain,Real.exp_le_exp]
  have hm : |t*d i| ≤ ‖d‖ := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)).trans
    exact norm_le_pi_norm d i
  exact (abs_le.mp hm).1

theorem dell_bound (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ)
    (t : ℝ) (x : Space) : |dell B d t x| ≤ ‖d‖ * ell B d t x := by
  rw [dell,ell,diagQ,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hm : |d i| ≤ ‖d‖ := norm_le_pi_norm d i
  have hs : 0 ≤ strain d t i := (Real.exp_pos _).le
  rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg (sq_nonneg ((ofONB B).coord x i)),← mul_assoc,
    mul_comm ‖d‖ (strain d t i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hs) (sq_nonneg _)

theorem linear_decay {a b y r : ℝ} (ha : 0 < a) (hy : b*r ≤ y) :
    Real.exp (-a*y) * y ≤ (2/a) * Real.exp (-(a/2*b)*r) := by
  have ht : y ≤ (2/a)*Real.exp (a/2*y) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith [Real.add_one_le_exp (a/2*y)]
  calc
    _ ≤ Real.exp (-a*y) * ((2/a) * Real.exp (a/2*y)) :=
      mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = (2/a)*Real.exp (-a*y + a/2*y) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

theorem bound_deriv (h : Unimodular L) (hw : 0 < w.re) (B : OrthonormalBasis Ax ℝ Space)
    (d : Ax → ℝ) :
    ∃ f : L → ℝ, Summable f ∧ ∀ v : L, ∀ t ∈ Set.Ioo (-1:ℝ) 1,
      ‖datom w B d t v.val‖ ≤ f v := by
  let a := pi*w.re
  have ha : 0 < a := mul_pos Real.pi_pos hw
  let b := Real.exp (-‖d‖)
  have hb : 0 < b := Real.exp_pos _
  refine ⟨_,(decay h (show 0 < a/2*b by positivity)).mul_left
    (‖(pi:ℂ)*w‖ * ‖d‖ * (2/a)),fun v t ht => ?_⟩
  rw [datom,norm_mul,norm_atom,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  have hl := linear_decay ha (ell_lower B d ht v.val)
  calc
    _ ≤ Real.exp (-a * ell B d t v.val) *
        (‖(pi:ℂ)*w‖ * (‖d‖ * ell B d t v.val)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dell_bound _ _ _ _)
        (norm_nonneg _)) (Real.exp_pos _).le
    _ = (‖(pi:ℂ)*w‖ * ‖d‖) * (Real.exp (-a * ell B d t v.val) * ell B d t v.val) := by ring
    _ ≤ _ := by
      rw [mul_assoc (‖(pi:ℂ)*w‖ * ‖d‖) (2/a)]
      exact mul_le_mul_of_nonneg_left hl (by positivity)

end
end Leech24.HarmonicTheta
