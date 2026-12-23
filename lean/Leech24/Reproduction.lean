import Leech24.FischerRadial

/-!
# The reproducing identity for powers of a linear form
-/
namespace Leech24.Zonal
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame MvPolynomial

structure Hom (n : ℕ) (p : Poly) : Prop where
  degree : euler p = n*p
  reproduce : ∀ x : Space, fischer n (lin x ^ n) p = (n.factorial:ℝ)^2 * eval x p

namespace Hom
variable {n : ℕ} {p r : Poly}

theorem one : Hom 0 1 := by
  constructor
  · simp [euler]
  · intro x; simp [fischer]

theorem zero (n : ℕ) : Hom n 0 := by
  constructor
  · simp [euler]
  · intro x; simp [fischer_zero]

theorem add (hp : Hom n p) (hr : Hom n r) : Hom n (p+r) := by
  constructor
  · rw [mul_add,← hp.degree,← hr.degree]
    simp only [euler,map_add,mul_add,Finset.sum_add_distrib]
  · intro x; rw [fischer_add,hp.reproduce,hr.reproduce,map_add,mul_add]

theorem sub (hp : Hom n p) (hr : Hom n r) : Hom n (p-r) := by
  constructor
  · rw [mul_sub,← hp.degree,← hr.degree]
    simp only [euler,map_sub,mul_sub,Finset.sum_sub_distrib]
  · intro x; rw [fischer_sub,hp.reproduce,hr.reproduce,map_sub,mul_sub]

theorem times (hp : Hom n p) (t : ℝ) : Hom n (C t*p) := by
  constructor
  · rw [mul_left_comm,← hp.degree]
    simp only [euler,D,pderiv_C_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  · intro x; rw [fischer_C,hp.reproduce,map_mul,eval_C]; ring

theorem nat (hp : Hom n p) (t : ℕ) : Hom n ((t:Poly)*p) := by
  rw [← map_natCast (C : ℝ →+* Poly)]
  exact hp.times t

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Poly) (h : ∀ i, Hom n (f i)) :
    Hom n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero n
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem variable_mul (hp : Hom n p) (i : Ax) : Hom (n+1) (X i*p) := by
  constructor
  · have he (j : Ax) : X j * D j (X i*p) =
        (if j=i then X j*p else 0) + X i*(X j*D j p) := by
      rw [D,pderiv_mul,pderiv_X,Pi.single_apply]
      by_cases h : i=j
      · subst i; simp; ring
      · simp [h,Ne.symm h]; ring
    rw [euler]
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),
      ← Finset.mul_sum]
    change X i*p + X i*euler p = _
    rw [hp.degree,Nat.cast_succ]; ring
  · intro x
    have he : D i (lin x^(n+1)) = (↑(n+1:ℕ):Poly) * (C (x i) * lin x^n) := by
      rw [D,pderiv_pow,Nat.add_sub_cancel]
      rw [show pderiv i (lin x) = _ from D_lin i x]
      ring
    rw [fischer_adj,he,symmetry n,fischer_nat,fischer_C,symmetry n,hp.reproduce,
      map_mul,eval_X,Nat.factorial_succ]
    push_cast
    ring

theorem lin_mul (hp : Hom n p) (x : Space) : Hom (n+1) (lin x*p) := by
  rw [lin,Finset.sum_mul]
  apply sum
  intro i
  rw [mul_assoc]
  exact (hp.variable_mul i).times _

theorem rad_mul (hp : Hom n p) : Hom (n+2) (rad*p) := by
  rw [rad,Finset.sum_mul]
  apply sum
  intro i
  rw [mul_assoc]
  exact (hp.variable_mul i).variable_mul i

end Hom

end
end Leech24.Zonal
