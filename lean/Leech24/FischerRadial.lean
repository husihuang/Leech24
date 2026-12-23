import Leech24.Fischer

/-!
# Orthogonality of harmonic polynomials to radial multiples
-/
namespace Leech24.Zonal
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame MvPolynomial

def lin (x : Space) : Poly := ∑ i, C (x i) * X i
def rad : Poly := ∑ i : Ax, X i * X i
def lap (p : Poly) := ∑ i : Ax, D i (D i p)
def direction (x : Space) (p : Poly) := ∑ i, C (x i)*D i p
def euler (p : Poly) := ∑ i, X i * D i p

theorem lin_eval (x y : Space) : eval y (lin x) = ⟪x,y⟫ := by
  simp [lin,coords_inner]

theorem rad_eval (y : Space) : eval y rad = q y := by
  simp [rad,q_coord,sq]

theorem D_lin (i : Ax) (x : Space) : D i (lin x) = C (x i) := by
  simp [lin,D,Pi.single_apply]

theorem D_rad (i : Ax) : D i rad = 2 * X i := by
  simp [rad,D,Pi.single_apply,Finset.sum_add_distrib,two_mul]

theorem fischer_rad (n : ℕ) (p r : Poly) :
    fischer (n+2) p (rad*r) = (n+2:ℝ)*(n+1)*fischer n (lap p) r := by
  rw [rad,Finset.sum_mul,fischer_sum,symmetry n (lap p),lap,fischer_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,fischer_adj,fischer_adj,symmetry n _ r,Nat.cast_succ]
  ring

theorem radial_zero (n : ℕ) (p r : Poly) (h : lap p = 0) : fischer n p (rad*r) = 0 := by
  match n with
  | 0 => simp [fischer,rad]
  | 1 =>
    rw [fischer]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [fischer,D,pderiv_mul]
    change _ * eval 0 (D i rad*r + rad * D i r) = 0
    rw [D_rad]
    simp [rad]
  | n+2 => rw [fischer_rad,h,symmetry,fischer_zero,mul_zero]

end
end Leech24.Zonal
