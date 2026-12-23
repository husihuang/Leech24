import Leech24.LiftProduct

/-!
# Equality of the projected polynomial coefficient and the number of real lifts (B6)
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Polynomial

variable {N : Submodule ℤ Space} {p k : ℤ} {r : ZVec} {g : Space} {n : ℕ}

def projected (p k : ℤ) (r : ZVec) (c : code N) : Polynomial ℂ :=
  C (1/2:ℂ)*(enumerator p k r c.val 1 +
    C ((-1:ℂ)^height c)*enumerator p k r c.val Complex.I)

theorem ExactGrid.projected_count (hN : ExactGrid N) (p k : ℤ) (r : ZVec)
    (c : code N) (n : ℕ) :
    (projected p k r c).coeff n = ((allowed p k r c n).card:ℂ) := by
  rw [projected,coeff_C_mul,coeff_add,coeff_C_mul,enum_coeff _ _ _ _ one_ne_zero,
    enum_coeff _ _ _ _ Complex.I_ne_zero,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.mul_sum,allowed,← Finset.sum_boole]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hn : n = energy a
  · simp only [hn,if_true,one_zpow,true_and]
    rw [one_div,inv_mul_eq_div]
    exact fourth_sign _ _ (hN.box_even c ha)
  · simp [hn,Ne.symm hn]

theorem ExactGrid.equation_B6 (hN : ExactGrid N) (hp : Small p) (hg : g ∈ N)
    (hr : p • g = iv r) (he : 2 ∣ tot r) (k : ℤ) (c : code N) (hn : n ≤ cutoff p) :
    (projected p k r c).coeff n = (Nat.card ↥(layer g p k c n):ℂ) := by
  rw [hN.projected_count,← Nat.card_congr (hN.layerEquiv hp hg hr he k c hn),
    Nat.card_eq_fintype_card,Fintype.card_coe]

theorem factor_size (hp : Small p) (k : ℤ) (r : ZVec) (c : Word) (i : Ax) :
    (coordinateBox p k r c i).card ≤ 3 := by
  let f := fun x : ℤ => (x+radius p)/(2*p)
  have he : (Finset.Icc (0:ℤ) 2).card = 3 := by decide
  rw [← he]
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    obtain ⟨⟨hx₁,hx₂⟩,_⟩ := (Finset.mem_filter.mp hx).imp_left Finset.mem_Icc.mp
    rw [Finset.mem_coe,Finset.mem_Icc]
    unfold f
    rcases hp with rfl|rfl <;> norm_num [radius] at * <;> omega
  · intro x hx y hy hxy
    obtain ⟨_,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,hy'⟩ := Finset.mem_filter.mp hy
    have h : 2*p ∣ x-y := by rw [← sub_sub_sub_cancel_right x y (residue p k r c i)]; exact dvd_sub hx' hy'
    unfold f at hxy
    rcases hp with rfl|rfl <;> norm_num [radius] at h hxy <;> omega

theorem box_size (hp : Small p) (k : ℤ) (r : ZVec) (c : Word) :
    (box p k r c).card ≤ 3^24 := by
  rw [box,Fintype.card_piFinset]
  apply le_trans (Finset.prod_le_prod' (fun i _ => factor_size hp k r c i))
  simp [Ax]

theorem digit_bound (hp : Small p) (k : ℤ) (r : ZVec) (c : code N) (n : ℕ) :
    2*(allowed p k r c n).card < 2^44 := by
  have hh := (Finset.card_filter_le (box p k r c.val)
    (fun a => energy a = n ∧ 4 ∣ tot a - 2*height c)).trans (box_size hp k r c.val)
  unfold allowed
  omega

end
end Leech24.Frame
