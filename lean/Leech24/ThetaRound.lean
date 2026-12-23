import Leech24.ThetaTranslate

/-!
# Rounding the two shell contributions outwards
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

def endpoint (up : Bool) (t : ℚ) := if up then (Input.real t).upper else (Input.real t).lower

def admissible (j : ℕ) (t : ℚ) :=
  decide (0 ≤ limit j) && decide (limit j ≤ mass j) &&
  (Input.real (-t*4)).small 512 && (Input.real (-t*(16/3))).small 512

def adjusted (j : ℕ) (up : Bool) (t : ℚ) : ℚ :=
  if j = 10 then 1 else
  1 + limit j*endpoint up (-t*4) + (mass j-limit j)*endpoint up (-t*(16/3))

theorem rounded {y : ℚ} (h : admissible j y = true) :
    (adjusted j false y:ℝ) ≤ adjust j y ∧ adjust j y ≤ (adjusted j true y:ℝ) := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ := Input.real_bounds h.1.2
  have h₂ := Input.real_bounds h.2
  have hp : 0 ≤ (limit j:ℝ) := by exact_mod_cast h.1.1.1
  have hq : 0 ≤ (mass j:ℝ)-limit j := sub_nonneg.mpr (by exact_mod_cast h.1.1.2)
  by_cases hn : j = 10
  · simp [adjusted,adjust,hn]
  simp only [adjusted,adjust,hn,if_false,endpoint,Bool.false_eq_true,if_true,Rat.cast_add,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_one]
  simp only [Rat.cast_mul,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂
  exact ⟨add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁.1 hp))
    (mul_le_mul_of_nonneg_left h₂.1 hq),
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁.2 hp))
    (mul_le_mul_of_nonneg_left h₂.2 hq)⟩

def exponent (j : ℕ) (r t : ℚ) := -(t-r)*(if j = 10 then 4 else 8)

theorem exponent_cast (j : ℕ) (r t : ℚ) :
    exp (exponent j r t) = decay j r t := by
  by_cases hn : j = 10 <;> simp [decay,exponent,damping,hn]

def offset (j : ℕ) (s : Seed) := s.u - factor j*adjusted j false s.r

def transported (j : ℕ) (s : Seed) (t : ℚ) := factor j*adjusted j true t +
  offset j s*endpoint (decide (0 ≤ offset j s)) (exponent j s.r t)

def readyAt (j : ℕ) (s : Seed) (t : ℚ) := decide (0 < s.r) && decide (s.r ≤ t) &&
  admissible j s.r && admissible j t && (Input.real (exponent j s.r t)).small 512

end
end Leech24.Auxiliary
