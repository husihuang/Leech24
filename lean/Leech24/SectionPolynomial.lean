import Leech24.SectionPolar
import Leech24.DesignPolynomial

/-!
# All real polynomials on the sphere in dimension 23
-/
namespace Leech24.Sections
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open MeasureTheory
open scoped InnerProductSpace
variable {v w : E} {f g : E → ℝ} {n k t : ℕ} {S : Finset E}

open Finset

theorem append_power (hf : Continuous f) (v w : E) (k n : ℕ)
    (hh : ∀ u, balance S (fun x => f x * ⟪x,u⟫^(k+n)) = 0) :
    balance S (fun x => f x * ⟪x,w⟫^n * ⟪x,v⟫^k) = 0 := by
  induction n generalizing k v with
  | zero => simpa using hh v
  | succ n ih =>
    have ht (u : E) : balance S (fun x => f x * ⟪x,w⟫^n * ⟪x,u⟫^(k+1)) = 0 := by
      apply ih u (k+1)
      rw [show k+1+n = k+n.succ by omega]
      exact hh
    have hc : Continuous (fun x => f x * ⟪x,w⟫^n) := by fun_prop
    simpa only [pow_succ,← mul_assoc] using polarize hc ht w v

theorem basis_coord (i : Axis) (x : E) : ⟪x,EuclideanSpace.basisFun Axis ℝ i⟫ = x i := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,mul_ite]

theorem coordinate_prod (hu : ∀ z ∈ S, ‖z‖ = 1) (hs : Uniform S t) (s : Finset Axis) (m : Axis → ℕ) (v : E)
    (h : k + ∑ i ∈ s, m i ≤ t) :
    balance S (fun x => (∏ i ∈ s, x i ^ m i) * ⟪x,v⟫^k) = 0 := by
  induction s using Finset.induction_on generalizing k v with
  | empty =>
    simp only [sum_empty,add_zero] at h
    simp only [prod_empty,one_mul,surface_power hu hs v h]
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    have hh (u : E) : balance S (fun x => (∏ j ∈ s, x j ^ m j) * ⟪x,u⟫^(k + m i)) = 0 :=
      ih u (by omega)
    have hc : Continuous (fun x : E => ∏ j ∈ s, x j ^ m j) := by fun_prop
    have ht := append_power hc v (EuclideanSpace.basisFun Axis ℝ i) k (m i) hh
    simp only [prod_insert hi]
    simpa only [basis_coord,mul_comm (∏ j ∈ s, _)] using ht

theorem polynomial (hu : ∀ z ∈ S, ‖z‖ = 1) (hs : Uniform S t) (p : MvPolynomial Axis ℝ) (hp : p.totalDegree ≤ t) :
    balance S (fun x => MvPolynomial.eval (fun i => x i) p) = 0 := by
  let term := fun (m : Axis →₀ ℕ) (x : E) => p.coeff m * ∏ i ∈ m.support, x i^m i
  have hc : ∀ m ∈ p.support, Continuous (term m) := by
    intro m _
    unfold term
    fun_prop
  change balance S (fun x => ∑ m ∈ p.support, term m x) = 0
  rw [balance_sum _ _ _ hc]
  apply sum_eq_zero
  intro m hm
  have hd : ∑ i ∈ m.support, m i ≤ t := (MvPolynomial.le_totalDegree hm).trans hp
  have he := coordinate_prod hu hs m.support m 0 (k := 0) (by simpa using hd)
  simp only [pow_zero,mul_one] at he
  rw [show term m = fun x : E => p.coeff m * ∏ i ∈ m.support, x i^m i by rfl,
    balance_mul,he,mul_zero]


def IsDesign (S : Finset E) (t : ℕ) : Prop :=
  S.Nonempty ∧ (∀ z ∈ S, ‖z‖ = 1) ∧
  ∀ p : MvPolynomial (Fin 23) ℝ, p.totalDegree ≤ t →
    (∑ z ∈ S, MvPolynomial.eval (fun i => z i) p) / (S.card:ℝ) =
    (∫ x : UnitSphere, MvPolynomial.eval (fun i => x.val i) p ∂surface) /
      surface.real Set.univ

theorem design (hn : S.Nonempty) (hu : ∀ z ∈ S, ‖z‖ = 1) (hs : Uniform S t) :
    IsDesign S t := by
  refine ⟨hn,hu,fun p hp => ?_⟩
  have he := sub_eq_zero.mp (polynomial hu hs p hp)
  have hc : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
  rw [div_eq_div_iff hc (show surface.real Set.univ ≠ 0 from area_pos.ne'),mul_comm,
    mul_comm _ (S.card:ℝ)]
  exact he.symm

end
end Leech24.Sections
