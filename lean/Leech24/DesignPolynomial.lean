import Leech24.DesignPolarize
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Quadrature for every real polynomial of total degree at most eleven
-/
namespace Leech24.Design
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Shell Rigidity MeasureTheory
open scoped InnerProductSpace
variable {v w : Space} {f g : Space → ℝ} {n k : ℕ}

open Finset

theorem append_power (hf : Continuous f) (v w : Space) (k n : ℕ)
    (hh : ∀ u, balance (fun x => f x * ⟪x,u⟫^(k+n)) = 0) :
    balance (fun x => f x * ⟪x,w⟫^n * ⟪x,v⟫^k) = 0 := by
  induction n generalizing k v with
  | zero => simpa using hh v
  | succ n ih =>
    have ht (u : Space) : balance (fun x => f x * ⟪x,w⟫^n * ⟪x,u⟫^(k+1)) = 0 := by
      apply ih u (k+1)
      rw [show k+1+n = k+n.succ by omega]
      exact hh
    have hc : Continuous (fun x => f x * ⟪x,w⟫^n) := by fun_prop
    simpa only [pow_succ,← mul_assoc] using polarize hc ht w v

theorem basis_coord (i : Ax) (x : Space) : ⟪x,basisVec i⟫ = x i := by
  simp [coords_inner,basis_at,mul_ite]

theorem coordinate_prod (s : Finset Ax) (m : Ax → ℕ) (v : Space)
    (h : k + ∑ i ∈ s, m i ≤ 11) :
    balance (fun x => (∏ i ∈ s, x i ^ m i) * ⟪x,v⟫^k) = 0 := by
  induction s using Finset.induction_on generalizing k v with
  | empty =>
    simp only [sum_empty,add_zero] at h
    simp only [prod_empty,one_mul,balance,surface_power v h,sub_self]
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    have hh (u : Space) : balance (fun x => (∏ j ∈ s, x j ^ m j) * ⟪x,u⟫^(k + m i)) = 0 :=
      ih u (by omega)
    have hc : Continuous (fun x : Space => ∏ j ∈ s, x j ^ m j) := by fun_prop
    have ht := append_power hc v (basisVec i) k (m i) hh
    simp only [prod_insert hi]
    simpa only [basis_coord,mul_comm (∏ j ∈ s, _)] using ht

theorem polynomial (p : MvPolynomial Ax ℝ) (hp : p.totalDegree ≤ 11) :
    balance (fun x => MvPolynomial.eval (fun i => x i) p) = 0 := by
  let term := fun (m : Ax →₀ ℕ) (x : Space) => p.coeff m * ∏ i ∈ m.support, x i^m i
  have hc : ∀ m ∈ p.support, Continuous (term m) := by
    intro m _
    unfold term
    fun_prop
  change balance (fun x => ∑ m ∈ p.support, term m x) = 0
  rw [balance_sum _ _ hc]
  apply sum_eq_zero
  intro m hm
  have hd : ∑ i ∈ m.support, m i ≤ 11 := (MvPolynomial.le_totalDegree hm).trans hp
  have he := coordinate_prod m.support m 0 (k := 0) (by simpa using hd)
  simp only [pow_zero,mul_one] at he
  rw [show term m = fun x : Space => p.coeff m * ∏ i ∈ m.support, x i^m i by rfl,
    balance_mul,he,mul_zero]

theorem spherical_11_design (p : MvPolynomial (Fin 24) ℝ) (hp : p.totalDegree ≤ 11) :
    (∑ z ∈ shell4, MvPolynomial.eval (fun i => z i / 2) p) / (shell4.card:ℝ) =
    (∫ x : UnitSphere, MvPolynomial.eval (fun i => x.val i) p ∂surface) /
      surface.real Set.univ := by
  have he := sub_eq_zero.mp (polynomial p hp)
  rw [eq_div_iff (show surface.real Set.univ ≠ 0 from area_pos.ne'),mul_comm]
  have hv (z : Space) (i : Ax) : unitPt z i = z i / 2 := by
    rw [unitPt,PiLp.smul_apply,smul_eq_mul]
    ring
  have hc : shell4.card = 196560 := first_card _
  simpa only [avg,hv,hc,Nat.cast_ofNat] using he.symm

end
end Leech24.Design
