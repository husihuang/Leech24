import Leech24.Equation26

/-!
# Two scalar inequalities suffice in each direction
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

theorem direction_bound {x u : ℝ} (hx : 0 < x) (ha : 0 < a) (ht : 0 < τ)
    (h₁ : 1 ≤ F a f x * exp (4*u)) (h₂ : F a f x * (2*a*τ/pi^2)^2 ≤ exp (4*u)) :
    direction a f τ x ≤ exp u := by
  have hp := Real.pi_pos
  have hv := F_pos hx a f
  have he : exp u ^ 4 = exp (4*u) := by rw [← Real.exp_nat_mul,Nat.cast_ofNat]
  apply max_le
  · apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Real.exp_pos _).le
    rw [he,inv_pow,fourth_four hx,inv_eq_one_div,div_le_iff₀ hv,mul_comm]
    exact h₁
  · apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Real.exp_pos _).le
    rw [he,div_pow,mul_pow,fourth_four hx,
      show sqrt (2*a*τ)^4 = (2*a*τ)^2 by
        rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]]
    apply le_trans _ h₂
    exact le_of_eq (by ring)

end
end Leech24.Intermediate
