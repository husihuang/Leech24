import Leech24.DensitySign
import Leech24.RelaxedDual

/-!
# Dual minimum and the relaxed elementary linear programming bound
-/
namespace Leech24.Laguerre
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Intermediate Polynomial
open Real (pi exp)
variable {P H Q K : ℝ[X]} {s t a b x : ℝ}
variable (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]

theorem Paired.near_density (hp : Paired P H) (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2.000001)
    (hd : ∀ x, 2.56 ≤ x → 0 ≤ H.eval (p₀*x)) (h₀ : 0 ≤ H.eval 0) :
    rho L * H.eval 0 ≤ ∑' v : L, phi P (q v.val) := by
  have hπ := lower_pi
  have hh := hp.lower L (b := 1) one_pos (by
    intro v hv hn
    have hl := Relaxed.dual_minimum (by simp [Space,Ax]) hm hc (recip_iff.mp hv) hn
    exact hd _ (hl.le.trans (le_mul_of_one_le_left (q_nonneg _) (stretch_ge one_pos))))
  simp only [div_one,one_mul] at hh
  have ht : 1 ≤ (pi/p₀)^12 := one_le_pow₀ ((one_le_div p₀_pos).mpr hπ)
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (rho_pos L).le ht) h₀) hh

theorem Paired.near_upper (hp : Paired P H) (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2.000001)
    (hd : ∀ x, 2.56 ≤ x → 0 ≤ H.eval (p₀*x)) (h₀ : 0 < H.eval 0)
    (hf : ∀ x, 4 ≤ x → P.eval (p₀*x) ≤ 0)
    {R : ℝ} (hr : P.eval 0 < R * H.eval 0) : rho L < R := by
  have hl := hp.near_density L hm hc hd h₀.le
  have ht : HasSum (fun v : L => if v = 0 then P.eval 0 else 0) (P.eval 0) := hasSum_ite_eq _ _
  have hs : Summable (fun v : L => phi P (q v.val)) := by simpa using phi_sum L P one_pos
  apply lt_of_mul_lt_mul_right _ h₀.le
  apply lt_of_le_of_lt hl
  apply lt_of_le_of_lt _ hr
  apply hasSum_le _ hs.hasSum ht
  intro v
  split
  next h => subst v; simp
  next h =>
    exact mul_nonpos_of_nonpos_of_nonneg (hf _ (hm _ v.property (fun he => h (Subtype.ext he))))
      (Real.exp_pos _).le

end
end Leech24.Laguerre
