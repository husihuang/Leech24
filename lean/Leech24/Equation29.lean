import Leech24.ThetaSum
import Leech24.LowerCertificate

/-!
# The normalized upper estimate for weighted theta functions
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

variable {D : Submodule ℤ Space} [DiscreteTopology D] [IsZLattice ℝ D]
  {j : ℕ} {ρ : ℝ} {R : Recipe}

open Short

def base (R : Recipe) (A : PairData) (j : ℕ) :=
  1 + A.P0 - R.z * mass j - R.v * limit j

def bound (R : Recipe) (A : PairData) (j : ℕ) :=
  base R A j / (85/100) - ((R.b*piBound/Band.rate)^12 / (2:ℚ)^j) * A.H0

def ready (R : Recipe) (A : PairData) (j : ℕ) :=
  decide (0 < base R A j) && decide (A.H0 < 0)

theorem base_cast (R : Recipe) (A : PairData) (j : ℕ) :
    (base R A j:ℝ) = 1 + A.P 0 - (R.z:ℝ)*mass j - R.v*limit j := by
  simp [base,PairData.real_P0]

theorem bound_cast (R : Recipe) (A : PairData) (j : ℕ) :
    (bound R A j:ℝ) =
      (base R A j:ℝ)/(85/100) - (((R.b:ℝ)*p₁/p₀)^12 / 2^j)*A.H 0 := by
  simp [bound,cast_piBound,Band.cast_rate,PairData.real_H0]

theorem Source.rpos (h : Source D j ρ) : 0 < ρ :=
  lt_trans (by norm_num : (0:ℝ) < 85/100) h.pos

theorem Source.equation29 (h : Source D j ρ) (he : R.Verified A)
    (hc : ready R A j = true) :
    mixture D R.l / ρ ≤ (bound R A j:ℝ) := by
  rw [ready,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hc
  have hr := h.rpos
  have ht : 0 < (base R A j:ℝ) := by exact_mod_cast hc.1
  have hh : A.H 0 < 0 := by rw [← A.real_H0]; exact_mod_cast hc.2
  have hi : mixture D R.l / ρ ≤
      (base R A j:ℝ)/ρ - (((R.b:ℝ)*pi/p₀)^12/2^j)*A.H 0 := by
    apply (div_le_iff₀ hr).mpr
    rw [sub_mul,div_mul_cancel₀ _ hr.ne',base_cast]
    have hd := h.poisson he
    rw [div_eq_mul_inv ρ] at hd
    rw [div_eq_mul_inv (_^12)]
    linarith only [h.upper he,hd]
  rw [bound_cast]
  apply hi.trans
  apply sub_le_sub (div_le_div_of_nonneg_left ht.le (by norm_num) h.pos.le)
  apply mul_le_mul_of_nonpos_right _ hh.le
  have hp := p₀_pos
  have hb := he.pos
  have hπ := Real.pi_pos
  gcongr
  exact upper_pi

def normalized (D : Submodule ℤ Space) (j : ℕ) (ρ t : ℝ) :=
  (multiplier j:ℝ)*thetaReal D t / ρ

theorem Source.normalized_bound (h : Source D j ρ) (he : R.Verified A)
    (hc : ready R A j = true) (hl : R.l = [(a,1)])
    (hu : multiplier j*bound R A j ≤ u) :
    normalized D j ρ a ≤ (u:ℝ) := by
  have ht := h.equation29 he hc
  rw [hl,mixture,mixture,Rat.cast_one,one_mul,add_zero] at ht
  rw [normalized,mul_div_assoc]
  have hp : 0 < (multiplier j:ℝ) := by rw [mult_cast]; positivity
  exact (mul_le_mul_of_nonneg_left ht hp.le).trans (by exact_mod_cast hu)

end
end Leech24.Auxiliary
