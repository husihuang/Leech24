import Leech24.ThetaRound

/-!
# Changing the direction of rounding with the sign of the coefficient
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

variable {y : ℚ} {s : Seed}

theorem signed_endpoint {m : ℚ} (hc : (Input.real y).small 512 = true) :
    (m:ℝ)*exp y ≤ (m:ℝ)*endpoint (decide (0 ≤ m)) y := by
  by_cases hm : 0 ≤ m
  · simp only [endpoint,hm,decide_true,if_true]
    exact mul_le_mul_of_nonneg_left (Input.real_bounds hc).2 (by exact_mod_cast hm)
  simp only [endpoint,hm,decide_false,Bool.false_eq_true,if_false]
  exact mul_le_mul_of_nonpos_left (Input.real_bounds hc).1 (by exact_mod_cast le_of_not_ge hm)

theorem Source.transported (h : Source D j ρ) (hv : s.Valid j) (hc : readyAt j s y = true) :
    normalized D j ρ y ≤ (Auxiliary.transported j s y:ℝ) := by
  simp only [readyAt,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hp,ht⟩,hl⟩,hu⟩,he⟩ := hc
  apply (h.translated (by exact_mod_cast hp) (by exact_mod_cast ht) (hv D ρ h)).trans
  rw [Auxiliary.transported,Rat.cast_add,Rat.cast_mul,Rat.cast_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (rounded hu).2 (factor_pos j).le) ?_
  rw [← exponent_cast]
  apply le_trans _ (signed_endpoint he)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [offset,Rat.cast_sub,Rat.cast_mul]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (rounded hl).1 (factor_pos j).le)

end
end Leech24.Auxiliary
