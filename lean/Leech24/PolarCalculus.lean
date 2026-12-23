import Leech24.Reproduction

/-!
# The radial and directional identities for the Laplacian
-/
namespace Leech24.Zonal
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame MvPolynomial

theorem D_mul (i : Ax) (p r : Poly) : D i (p*r) = D i p*r + p*D i r := pderiv_mul

theorem D_nat (i : Ax) (n : ℕ) (p : Poly) : D i ((n:Poly)*p) = (n:Poly)*D i p := by
  rw [D_mul,D_const,zero_mul,zero_add]

theorem direction_lin (x : Space) : direction x (lin x) = C (q x) := by
  simp only [direction,D_lin,q_coord,map_sum,map_mul,sq]

theorem direction_rad (x : Space) : direction x rad = 2 * lin x := by
  rw [direction,lin,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_rad]; ring

theorem direction_mul (x : Space) (p r : Poly) :
    direction x (p*r) = direction x p*r + p*direction x r := by
  rw [direction,direction,direction,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_mul]; ring

theorem direction_nat (x : Space) (n : ℕ) (p : Poly) :
    direction x ((n:Poly)*p) = (n:Poly)*direction x p := by
  rw [direction_mul]
  simp only [direction,D_const,mul_zero,Finset.sum_const_zero,zero_mul,zero_add]

theorem direction_sub (x : Space) (p r : Poly) :
    direction x (p-r) = direction x p-direction x r := by
  simp only [direction,map_sub,mul_sub,Finset.sum_sub_distrib]

theorem lap_nat (n : ℕ) (p : Poly) : lap ((n:Poly)*p) = (n:Poly)*lap p := by
  simp only [lap,D_nat,Finset.mul_sum]

theorem lap_sub (p r : Poly) : lap (p-r) = lap p-lap r := by
  simp only [lap,map_sub,Finset.sum_sub_distrib]

theorem lap_lin (x : Space) : lap (lin x) = 0 := by
  rw [lap]
  exact Finset.sum_eq_zero fun i _ => by rw [D_lin,D,pderiv_C]

theorem lap_lin_mul (x : Space) (p : Poly) :
    lap (lin x*p) = 2*direction x p + lin x*lap p := by
  rw [lap,direction,lap,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : D i (C (x i) : Poly) = 0 := pderiv_C
  rw [D_mul,D_lin,map_add,D_mul,he,D_mul,D_lin]
  ring

theorem lap_rad_mul (p : Poly) : lap (rad*p) = 48*p + 4*euler p + rad*lap p := by
  have hh (i) : D i (D i (rad*p)) = 2*p + 4*(X i*D i p) + rad*D i (D i p) := by
    have he : D i (2*X i) = 2 := by
      rw [D_mul,show D i 2 = 0 from D_const i 2,D,pderiv_X_self]
      ring
    rw [D_mul,D_rad,map_add,D_mul,he,D_mul,D_rad]
    ring
  rw [lap]
  simp only [hh,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    ← Finset.mul_sum]
  rw [show Fintype.card Ax = 24 by simp [Ax],euler,lap]
  push_cast
  ring

end
end Leech24.Zonal
