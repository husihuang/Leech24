import Leech24.Equation9

/-!
# The dual sign condition with an arbitrary scale
-/
namespace Leech24.Laguerre
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Intermediate Polynomial
open Real (pi exp)
variable {P H Q K : ℝ[X]} {s t a b x : ℝ}
variable (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]

theorem phi_sum (P : ℝ[X]) (hb : 0 < b) : Summable fun v : L => phi P (q v.val/b) := by
  have hs := poly_sum L P (div_pos p₀_pos hb)
  simpa only [phi,div_mul_eq_mul_div,mul_div_assoc] using hs

theorem phi_times (P : ℝ[X]) (hb : 0 < b) : Summable fun v : L => phi P (b*q v.val) := by
  have hs := poly_sum L P (mul_pos p₀_pos hb)
  simpa only [phi,mul_assoc] using hs

theorem stretch_ge (hb : 0 < b) : b ≤ stretch b := by
  apply le_mul_of_one_le_right hb.le
  exact one_le_pow₀ ((one_le_div p₀_pos).mpr lower_pi)

theorem stretch_pos (hb : 0 < b) : 0 < stretch b := hb.trans_le (stretch_ge hb)

@[simp] theorem phi_zero (P : ℝ[X]) : phi P 0 = P.eval 0 := by simp [phi,value]

theorem phi_sign (h : 0 ≤ P.eval (p₀*x)) : 0 ≤ phi P x :=
  mul_nonneg h (Real.exp_pos _).le

theorem Paired.lower (hp : Paired P H) (hb : 0 < b)
    (hd : ∀ v ∈ recip L, v ≠ 0 → 0 ≤ H.eval (p₀*(stretch b*q v))) :
    rho L * (b*pi/p₀)^12 * H.eval 0 ≤ ∑' v : L, phi P (q v.val/b) := by
  rw [hp.identity L hb]
  have hu := rho_pos L
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : HasSum (fun v : recip L => if v = 0 then H.eval 0 else 0) (H.eval 0) :=
    hasSum_ite_eq _ _
  apply hasSum_le _ ht (phi_times (recip L) H (stretch_pos hb)).hasSum
  intro v
  split
  next h => subst v; simp
  next h => exact phi_sign (hd _ v.property (fun he => h (Subtype.ext he)))

end
end Leech24.Laguerre
