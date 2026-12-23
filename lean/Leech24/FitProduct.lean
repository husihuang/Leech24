import Leech24.DirectionBound

/-!
# The quadratic majorant in Section 5.2
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}

open Real (exp)
variable {P : Space →ₗ[ℝ] Space} {u v w T D : ℝ}

def quad (u v w x : ℝ) := u+v*x+w*x^2

structure Fit (a f τ u v w : ℝ) : Prop where
  nonneg : 0 ≤ v ∧ 0 ≤ w
  first : ∀ x, -51/100 ≤ x → x ≤ 75/100 → 1 ≤ F a f (1+x)*exp (4*quad u v w x)
  second : ∀ x, -51/100 ≤ x → x ≤ 75/100 →
    F a f (1+x)*(2*a*τ/pi^2)^2 ≤ exp (4*quad u v w x)

theorem Fit.majorize (h : Fit a f τ u v w) (ha : 0 < a) (ht : 0 < τ)
    (hw : MetricWindow P) (hg : Diagonalizes P b r)
    (hT : traceH P ≤ T) (hD : frobSq P ≤ D) :
    (∏ i, direction a f τ (r i)) ≤ exp (24*u+v*T+w*D) := by
  have he (i : Ax) : direction a f τ (r i) ≤ exp (quad u v w (r i-1)) := by
    obtain ⟨hl,hu⟩ := hg.range hw i
    have hl' : -51/100 ≤ r i-1 := by linarith only [hl]
    have hu' : r i-1 ≤ 75/100 := by linarith only [hu]
    apply direction_bound (hg.pos hw i) ha ht
    · simpa using h.first _ hl' hu'
    · simpa using h.second _ hl' hu'
  apply le_trans (Finset.prod_le_prod (fun i _ => (direction_pos (hg.pos hw i) a f τ).le)
    (fun i _ => he i))
  rw [← Real.exp_sum,Real.exp_le_exp]
  simp only [quad,Finset.sum_add_distrib,← Finset.mul_sum,hg.trace,hg.frob,
    Finset.sum_const,Finset.card_univ,show Fintype.card Ax = 24 by simp [Ax],nsmul_eq_mul,
    Nat.cast_ofNat]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hT h.nonneg.1))
    (mul_le_mul_of_nonneg_left hD h.nonneg.2)

end
end Leech24.Intermediate
