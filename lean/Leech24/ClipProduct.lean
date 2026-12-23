import Leech24.Direction

/-!
# Product of all clipped factors
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}

theorem prod_sqrt (hz : ∀ i, 0 < z i) :
    sqrt (∏ i, z i) = ∏ i, sqrt (z i) := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Finset.prod_nonneg fun i _ => (hz i).le),← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => (Real.sq_sqrt (hz i).le).symm

def clipped (a f τ : ℝ) (r : Ax → ℝ) (i : Ax) := min (profile a f r i) (pi^2/τ)

theorem clipped_pos (ha : 0 < a) (f : ℝ) (ht : 0 < τ) (hr : ∀ i, 0 < r i) (i : Ax) :
    0 < clipped a f τ r i :=
  lt_min (profile_pos ha f hr i) (div_pos (pow_pos Real.pi_pos _) ht)

theorem clip_product (ha : 0 < a) (f : ℝ) (ht : 0 < τ) (hr : ∀ i, 0 < r i) :
    (∏ i, fourth a f (r i)) / sqrt (∏ i, clipped a f τ r i) =
    (∏ i, direction a f τ (r i)) / (2*a)^12 := by
  rw [prod_sqrt (clipped_pos ha f ht hr), ← Finset.prod_div_distrib]
  unfold clipped profile
  simp only [direction_factor (hr _) ha f ht, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, show Fintype.card Ax = 2*12 by simp [Ax],pow_mul,Real.sq_sqrt (by positivity : 0 ≤ 2*a)]

end
end Leech24.Intermediate
