import Leech24.FitBands

/-!
# Extension of the certificate to both endpoints of the spectral window
-/
namespace Leech24.QuadraticFit
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate
open Real (exp pi)
variable {x t : ℝ} {a f b c d τ : ℚ} {w : ℕ} {B : Band}

namespace Param
variable {p : Param} {u : Tone} {cs : List ℚ}

def good (p : Param) (u : Tone) :=
  decide (1 < u.a) && decide (0 < u.f) && decide (u.f ≤ 8) && decide (0 < p.tau) &&
  decide (0 ≤ p.c) && decide (0 ≤ p.d)

def domain (p : Param) (u : Tone) (w : ℕ) (cs : List ℚ) :=
  chain (p.tests u w) true (75/100) (-51/100) cs

theorem covered (hc : p.domain u w cs = true) (hl : -51/100 ≤ x) (hu : x ≤ 75/100) :
    0 ≤ p.left u x ∧ 0 ≤ p.right u x := by
  unfold domain at hc
  have hu' : x ≤ ((75/100:ℚ):ℝ) := by simpa using hu
  rcases hu'.eq_or_lt with he|he
  · subst x
    obtain ⟨i,j,hi,hj,hk⟩ := last_band (by norm_num : ((-51/100:ℚ):ℝ) < ((75/100:ℚ):ℝ)) hc
    exact band hi hj.le hk
  obtain ⟨i,j,hi,hj,hk⟩ := chain_ok hc (by simpa using hl : ((-51/100:ℚ):ℝ) ≤ x) he
  exact band hi hj hk.le

theorem scale_upper (ha : 0 < (a:ℝ)) (ht : 0 < (p.tau:ℝ)) :
    (2*(a:ℝ)*p.tau/pi^2)^2 ≤ (p.scale a:ℝ) := by
  simp only [scale,Rat.cast_pow,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Band.cast_rate]
  have hp := p₀_pos
  gcongr
  exact lower_pi

theorem fit (hg : p.good u = true) (hc : p.domain u w cs = true) :
    Fit u.a u.f p.tau p.b p.c p.d := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨ha,hf⟩,hf'⟩,ht⟩,hv⟩,hw⟩ := hg
  have ha' : 1 < (u.a:ℝ) := by exact_mod_cast ha
  have h {x : ℝ} := bracket (x := x) ha' (by exact_mod_cast hf : 0 < (u.f:ℝ)) (by exact_mod_cast hf')
  refine ⟨⟨by exact_mod_cast hv,by exact_mod_cast hw⟩,?_,?_⟩
  · intro x hl hu
    have hh := (covered hc hl hu).1
    rw [left,sub_nonneg] at hh
    have hp : 0 ≤ central u.a u.f x - (ε:ℝ) := by
      unfold central
      norm_num [ε]
      nlinarith only [hl,sq_nonneg (x+51/100),sq_nonneg (((u.f:ℝ)*(1+x)-2*p₀)/(u.a:ℝ))]
    exact (hh.trans (mul_le_mul_of_nonneg_left (taylor_lower (p.v x)) hp)).trans
      (mul_le_mul_of_nonneg_right (h hl hu).1 (Real.exp_pos _).le)
  intro x hl hu
  have hh := (covered hc hl hu).2
  rw [right,sub_nonneg] at hh
  apply le_trans _ (hh.trans (taylor_lower _))
  have he := (h hl hu).2
  exact mul_le_mul he (scale_upper (by linarith only [ha']) (by exact_mod_cast ht))
    (sq_nonneg _) ((F_pos (by linarith only [hl] : 0 < 1+x) u.a u.f).le.trans he)

end Param
end
end Leech24.QuadraticFit
