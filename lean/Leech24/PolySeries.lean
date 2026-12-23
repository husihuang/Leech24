import Leech24.PolyDecay

/-!
# Absolute convergence of polynomial-weighted lattice theta sums
-/
namespace Leech24.Laguerre
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Intermediate Polynomial
open Real (pi exp)
variable {P H Q K : ℝ[X]} {s t a b x : ℝ}
variable (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]

def weighted (L : Submodule ℤ Space) (P : ℝ[X]) (s : ℝ) :=
  ∑' v : L, value P (s*q v.val)

def scaled (L : Submodule ℤ Space) (P : ℝ[X]) (s : ℝ) := s^6 * weighted L P s

theorem exp_sum (hs : 0 < s) :
    Summable fun v : L => exp (-s*q v.val) := by
  have h := lattice_form L (EuclideanSpace.basisFun Ax ℝ) (fun _ => hs)
  simpa only [diagQ,← Finset.mul_sum,← Coordinates.q_eq,neg_mul] using h

theorem poly_sum (P : ℝ[X]) (hs : 0 < s) :
    Summable fun v : L => value P (s*q v.val) := by
  obtain ⟨R,hR,h⟩ := value_bound P
  apply ((exp_sum L (half_pos hs)).mul_left R).of_norm_bounded
  intro v
  rw [Real.norm_eq_abs,show -(s/2)*q v.val = -(s*q v.val/2) by ring]
  exact h _ (mul_nonneg hs.le (q_nonneg _))

theorem scaled_sum (P : ℝ[X]) (hs : 0 < s) :
    HasSum (fun v : L => s^6 * value P (s*q v.val)) (scaled L P s) :=
  ((poly_sum L P hs).hasSum.mul_left (s^6))

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem scaled_eq (P : ℝ[X]) (s : ℝ) :
    scaled L P s = ∑' v : L, s^6 * value P (s*q v.val) := by
  rw [tsum_mul_left]; rfl

end
end Leech24.Laguerre
