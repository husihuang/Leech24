import Leech24.BlockLabels

/-!
# Signed expansion with integer weights under the sextet involution
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

variable {R S : Mult I} {g : Rot}

def phase (c : I → Ax) (p : Choice I) : ℝ :=
  ∏ a, (coef (refineBy c p a) (c a) : ℝ)

theorem abs_phase (c : I → Ax) (p : Choice I) : |phase c p| = 1 := by
  rw [phase,Finset.abs_prod]
  apply prod_eq_one
  intro a _
  rw [refineBy]
  rcases coef_sign (c a) (p a) with h|h <;> simp [h]

theorem two_U (i : Ax) :
    (2:ℝ) • U (basisVec i) =
      ∑ j, (coef (seat (tetrad i) j) i:ℝ) • basisVec (seat (tetrad i) j) := by
  rw [U_basis,smul_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_smul,mul_div_cancel₀ _ (by norm_num)]

theorem Stable.expansion (hr : Stable R) (c : I → Ax) :
    2 ^ Fintype.card I * entry R c =
      ∑ p : Choice I, phase c p * entry R (refineBy c p) := by
  have h := R.map_smul_univ (fun _ => (2:ℝ)) (fun a => U (basisVec (c a)))
  rw [hr U U_mem (fun a => basisVec (c a)),prod_const,card_univ,smul_eq_mul] at h
  simp only [two_U] at h
  exact h.symm.trans (expand R (fun a j => (coef (seat (tetrad (c a)) j) (c a):ℝ))
    (fun a j => seat (tetrad (c a)) j))

theorem split_strict (hc : (labels c).card * 2 < Fintype.card I) :
    ((unsplit c).card:ℝ) < 2 ^ Fintype.card I := by
  have hh : 4^(labels c).card = 2^((labels c).card * 2) := by
    rw [Nat.mul_comm,pow_mul]; rfl
  have ht := (unsplit_card c).trans_eq hh
  exact_mod_cast ht.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hc)

theorem Stable.split_nonzero (hr : Stable R) (hh : Fintype.card I ≤ 8)
    (hc : (labels c).card * 2 < Fintype.card I) (hn : entry R c ≠ 0) :
    ∃ p, ¬Same c (refineBy c p) ∧ entry R (refineBy c p) ≠ 0 := by
  by_contra! hz
  have he := hr.expansion c
  rw [← sum_subset (subset_univ (unsplit c)) (fun p _ hp => by
    rw [hz p (fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩)),mul_zero])] at he
  have ha := abs_sum_le_sum_abs (fun p => phase c p * entry R (refineBy c p)) (unsplit c)
  rw [← he,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^Fintype.card I)] at ha
  have eq : ∑ p ∈ unsplit c, |phase c p * entry R (refineBy c p)| =
      (unsplit c).card * |entry R c| := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro p hp
    rw [abs_mul,abs_phase,one_mul,hr.same (by omega : (labels c).card ≤ 5) (mem_filter.mp hp).2]
  rw [eq] at ha
  exact ha.not_gt (mul_lt_mul_of_pos_right (split_strict hc) (abs_pos.mpr hn))

end
end Leech24.Symmetry
