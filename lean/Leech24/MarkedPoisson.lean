import Leech24.MarkedSource
import Leech24.Equation29

/-!
# The Poisson bound with a nonradial mark on the intermediate lattice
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

theorem MarkedSource.upper (h : MarkedSource D j ρ) (he : R.Extended A) :
    (∑' v : D, phi A.primal (q v.val/R.b)) + (R.z:ℝ)*mass j +
      (R.v:ℝ)*limit j + mixture D R.l ≤ A.P 0 + 1 := by
  obtain ⟨N,hn,hs⟩ := h.short
  obtain ⟨m,hm,hz,ha⟩ := h.classes
  have hf := (phi_sum D A.primal he.pos).hasSum
  have hh := ((hf.add (hm.mul_left (R.z:ℝ))).add (hs.mul_left (R.v:ℝ))).add
    (psi_sum D he.pos he.decay)
  have ht : HasSum (fun v : D => if v = 0 then A.P 0 + 1 else 0) (A.P 0 + 1) :=
    hasSum_ite_eq _ _
  apply le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonpos_left hn he.sign)) le_rfl)
  apply hasSum_le _ hh ht
  intro v
  split
  next h₀ => subst v; simp [psi_zero,he.norm,hz,shortWeight,he.pair.toValid.left0]
  next h₀ => exact he.marked (h.min _ v.property (fun hzero => h₀ (Subtype.ext hzero))) (ha v h₀)

theorem MarkedSource.poisson (h : MarkedSource D j ρ) (he : R.Extended A) :
    ρ / 2^j * ((R.b:ℝ)*pi/p₀)^12 * A.H 0 ≤
      ∑' v : D, phi A.primal (q v.val/R.b) := by
  rw [← h.index,← he.pair.toValid.right0]
  apply A.paired.lower D he.pos
  intro v hv hn
  apply he.pair.lower
  rw [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat,mul_comm _ (R.b:ℝ)]
  exact mul_le_mul (stretch_ge he.pos) (h.dual _ hv hn) (by norm_num) (stretch_pos he.pos).le

theorem MarkedSource.rpos (h : MarkedSource D j ρ) : 0 < ρ :=
  lt_trans (by norm_num : (0:ℝ) < 85/100) h.pos

theorem MarkedSource.equation29 (h : MarkedSource D j ρ) (he : R.Extended A)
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

theorem MarkedSource.normalized_bound (h : MarkedSource D j ρ) (he : R.Extended A)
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
