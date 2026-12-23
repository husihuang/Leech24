import Leech24.ThetaSource

/-!
# Both sides of the scaled Poisson comparison for the intermediate lattice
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

def mixture (D : Submodule ℤ Space) : List (ℚ × ℚ) → ℝ
  | [] => 0
  | (r,v)::l => (v:ℝ)*thetaReal D r + mixture D l

theorem psi_sum (D : Submodule ℤ Space) [DiscreteTopology D] [IsZLattice ℝ D]
    (hb : 0 < (b:ℝ)) (hc : decreasing b l = true) :
    HasSum (fun y : D => psi (q y.val) l) (mixture D l) := by
  induction l with
  | nil => simp only [psi,mixture]; exact hasSum_zero
  | cons p l ih =>
    obtain ⟨r,v⟩ := p
    simp only [decreasing,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hh := (Rat.cast_lt (K := ℝ)).mpr hc.1.1
    rw [Band.cast_rate,Rat.cast_mul] at hh
    have hr := pos_of_mul_pos_right (p₀_pos.trans hh) hb.le
    exact ((exp_sum D hr).hasSum.mul_left (v:ℝ)).add (ih hc.2)

theorem Source.upper (h : Source D j ρ) (he : R.Verified A) :
    (∑' v : D, phi A.primal (q v.val/R.b)) + (R.z:ℝ)*mass j +
      (R.v:ℝ)*limit j + mixture D R.l ≤ A.P 0 + 1 := by
  obtain ⟨N,hn,hs⟩ := h.short
  have hf := (phi_sum D A.primal he.pos).hasSum
  have hh := ((hf.add (h.classes.mul_left (R.z:ℝ))).add (hs.mul_left (R.v:ℝ))).add
    (psi_sum D he.pos he.decay)
  have ht : HasSum (fun v : D => if v = 0 then A.P 0 + 1 else 0) (A.P 0 + 1) :=
    hasSum_ite_eq _ _
  apply le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonpos_left hn he.sign)) le_rfl)
  apply hasSum_le _ hh ht
  intro v
  split
  next h₀ => subst v; simp [psi_zero,he.norm,weight,shortWeight,he.pair.toValid.left0]
  next h₀ => exact he.point (h.min _ v.property (fun hz => h₀ (Subtype.ext hz)))

theorem Source.poisson (h : Source D j ρ) (he : R.Verified A) :
    ρ / 2^j * ((R.b:ℝ)*pi/p₀)^12 * A.H 0 ≤
      ∑' v : D, phi A.primal (q v.val/R.b) := by
  rw [← h.index,← he.pair.toValid.right0]
  apply A.paired.lower D he.pos
  intro v hv hn
  apply he.pair.lower
  rw [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat,mul_comm _ (R.b:ℝ)]
  exact mul_le_mul (stretch_ge he.pos) (h.dual _ hv hn) (by norm_num) (stretch_pos he.pos).le

end
end Leech24.Auxiliary
