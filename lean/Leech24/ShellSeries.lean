import Leech24.ThetaFourteen

/-!
# Regrouping the weighted theta series by integral half norms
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

theorem level_exists (h : Unimodular L) (x : L) : ∃ k : ℕ, q x.val = 2*k := by
  obtain ⟨j,hj⟩ := h.even x x.property
  have ht : 0 ≤ j := by exact_mod_cast (show (0:ℝ) ≤ j by linarith [q_nonneg x.val])
  exact ⟨j.toNat,by rwa [← Int.cast_natCast,Int.toNat_of_nonneg ht]⟩

def level (h : Unimodular L) (x : L) := (level_exists h x).choose

theorem level_iff (h : Unimodular L) (x : L) (k : ℕ) :
    level h x = k ↔ q x.val = 2*k := by
  have he : q x.val = 2*level h x := (level_exists h x).choose_spec
  rw [he,mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),Nat.cast_inj]

def fibre (h : Unimodular L) (k : ℕ) : Set L := (level h) ⁻¹' {k}

def coef (h : Unimodular L) (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (k : ℕ) :=
  ∑' v : fibre h k, term B d (1/2) v.val.val

def ratio (w : ℂ) := Complex.exp (-(2*pi:ℂ)*(w-1/2))

theorem ratio_norm (w : ℂ) : ‖ratio w‖ = Real.exp (-(2*pi)*(w.re-1/2)) := by
  rw [ratio,Complex.norm_exp]
  congr 1
  rw [show -(2*pi:ℂ) = ((-(2*pi):ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul]
  simp

theorem level_term (h : Unimodular L) (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ)
    (w : ℂ) (k : ℕ) (v : fibre h k) :
    term B d w v.val.val = term B d (1/2) v.val.val * ratio w ^ k := by
  have he := (level_iff h v.val k).mp v.property
  rw [term,term,he,ratio,← Complex.exp_nat_mul,mul_assoc,← Complex.exp_add]
  congr 2
  push_cast; ring

theorem expansion (h : Unimodular L) (hw : 0 < w.re)
    (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) :
    HasSum (fun k => coef h B d k * ratio w ^ k) (weighted L B d w) := by
  refine ((weighted_summable h hw B d).hasSum.tsum_fiberwise (level h)).congr_fun ?_
  intro k
  rw [coef,← tsum_mul_right]
  exact (tsum_congr (level_term h B d w k)).symm

theorem coef_sum (h : Unimodular L) (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) :
    Summable (coef h B d) := by
  have hv := expansion h (w := 1/2) (by norm_num) B d
  simpa [ratio] using hv.summable

theorem coef_zero (h : Unimodular L) (B : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) :
    coef h B d 0 = 0 := by
  have he (v : fibre h 0) : term B d (1/2) v.val.val = 0 := by
    have hh := (level_iff h v.val 0).mp v.property
    simp only [Nat.cast_zero,mul_zero,q_eq_zero] at hh
    simp [term,hh,diagQ]
  rw [coef,tsum_congr he,tsum_zero]

end
end Leech24.HarmonicTheta
