import Leech24.SignedBox
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Expanding the signed product one integer coordinate at a time
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Polynomial

def enumerator (p k : ℤ) (r : ZVec) (c : Word) (t : ℂ) : Polynomial ℂ :=
  ∏ i, ∑ x ∈ coordinateBox p k r c i, C (t^x) * X^((x^2).toNat)

theorem energy_sum (a : ZVec) : energy a = ∑ i, (a i ^ 2).toNat := by
  apply Int.ofNat_inj.mp
  rw [energy_int,normNum_eq,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (Int.toNat_of_nonneg (sq_nonneg _)).symm

theorem signed_product {t : ℂ} (ht : t ≠ 0) (a : ZVec) (s : Finset Ax) :
    ∏ i ∈ s, t^(a i) = t ^ (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ ht]

theorem enum_expand (p k : ℤ) (r : ZVec) (c : Word) {t : ℂ} (ht : t ≠ 0) :
    enumerator p k r c t = ∑ a ∈ box p k r c, C (t ^ tot a) * X^(energy a) := by
  rw [enumerator,Finset.prod_univ_sum,box]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib,← map_prod,signed_product ht,Finset.prod_pow_eq_pow_sum,energy_sum]
  rfl

theorem enum_coeff (p k : ℤ) (r : ZVec) (c : Word) {t : ℂ} (ht : t ≠ 0) (n : ℕ) :
    (enumerator p k r c t).coeff n =
      ∑ a ∈ box p k r c, if n = energy a then t ^ tot a else 0 := by
  rw [enum_expand _ _ _ _ ht,finset_sum_coeff]
  exact Finset.sum_congr rfl fun _ _ => coeff_C_mul_X_pow _ _ _

variable {N : Submodule ℤ Space} {p k : ℤ} {r a : ZVec}

theorem ExactGrid.box_even (hN : ExactGrid N) (c : code N) (ha : a ∈ box p k r c.val) :
    2 ∣ tot a := by
  obtain ⟨z,rfl⟩ := coords_num.mp (box_mem.mp ha).2
  obtain ⟨m,hm⟩ := hN.even_wt c.property
  rw [numerator_sum,hm]
  exact ⟨k*tot r+p*m+p*tot z,by ring⟩

theorem fourth_sign (h s : ℤ) (he : 2 ∣ s) :
    (1 + (-1:ℂ)^h * Complex.I^s) / 2 = if 4 ∣ s-2*h then 1 else 0 := by
  have ha : (-1:ℂ)^h * Complex.I^s = Complex.I^(2*h+s) := by
    rw [zpow_add₀ Complex.I_ne_zero,zpow_mul,zpow_ofNat,Complex.I_sq]
  have hb (m : ℤ) : Complex.I^(4*m) = 1 := by
    rw [zpow_mul,zpow_ofNat,Complex.I_pow_four,one_zpow]
  rw [ha]
  split
  next hu =>
    obtain ⟨m,hm⟩ := (show 4 ∣ 2*h+s by omega)
    rw [hm,hb]; norm_num
  next hu =>
    obtain ⟨m,hm⟩ := (show 4 ∣ 2*h+s-2 by omega)
    rw [show 2*h+s = 4*m+2 by omega,zpow_add₀ Complex.I_ne_zero,hb,zpow_ofNat,Complex.I_sq]
    norm_num

end
end Leech24.Frame
