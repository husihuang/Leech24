import Leech24.ShortBlock

/-!
# Second moments and repeated columns of a shortened code
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def SameBit (C : BCode) (i j : Ax) := ∀ c : C, spin c.val i = spin c.val j
def copies (C : BCode) (s : Finset Ax) (i : Ax) := s.filter (SameBit C i)
def multiplicity (C : BCode) (s : Finset Ax) (i : Ax) := (copies C s i).card
def pairCount (C : BCode) (s : Finset Ax) := ∑ i ∈ s, multiplicity C s i

variable {C : BCode} {s : Finset Ax} {i j : Ax}

theorem SameBit.symm (h : SameBit C i j) : SameBit C j i := fun x => (h x).symm

theorem mem_copies : j ∈ copies C s i ↔ j ∈ s ∧ SameBit C i j := Finset.mem_filter

theorem copies_eq (h : SameBit C i j) (s : Finset Ax) : copies C s i = copies C s j := by
  ext k
  unfold SameBit at h
  simp only [mem_copies,SameBit,h]

theorem mult_pos (C : BCode) (hi : i ∈ s) : 1 ≤ multiplicity C s i :=
  Finset.card_pos.mpr ⟨i,mem_copies.mpr ⟨hi,fun _ => rfl⟩⟩

theorem count_lower (C : BCode) (s : Finset Ax) : s.card ≤ pairCount C s := by
  simpa [pairCount] using Finset.sum_le_sum (s := s) (fun _ h => mult_pos C h)

theorem mult_count (C : BCode) (s : Finset Ax) (i : Ax) :
    s.card + multiplicity C s i ^ 2 ≤ pairCount C s + multiplicity C s i := by
  let t := copies C s i
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hh : (∑ j ∈ t, multiplicity C s j) = multiplicity C s i ^ 2 := by
    have he : ∀ j ∈ t, multiplicity C s j = multiplicity C s i :=
      fun _ h => congrArg Finset.card (copies_eq (mem_copies.mp h).2 s).symm
    rw [Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul,sq]
    rfl
  have hr : (s \ t).card ≤ ∑ j ∈ s \ t, multiplicity C s j := by
    simpa using Finset.sum_le_sum (s := s \ t)
      (fun j hj => mult_pos C (Finset.mem_sdiff.mp hj).1)
  rw [pairCount,← Finset.sum_sdiff ht,hh]
  rw [Finset.card_sdiff_of_subset ht] at hr
  change s.card - multiplicity C s i ≤ _ at hr
  omega

theorem spin_sq (c : Word) (i : Ax) : spin c i * spin c i = 1 := by
  rcases spin_cases c i with h|h <;> rw [h] <;> norm_num

theorem spin_corr (C : BCode) (i j : Ax) :
    (∑ c : C, spin c.val i * spin c.val j) = if SameBit C i j then (Nat.card C:ℝ) else 0 := by
  split
  next h =>
    have he (c : C) : spin c.val i * spin c.val j = 1 := by rw [h c,spin_sq]
    simp [he,Nat.card_eq_fintype_card]
  next h =>
    obtain ⟨y,hy⟩ := not_forall.mp h
    have hv : spin y.val i * spin y.val j = -1 := by
      rcases spin_cases y.val i with hi|hi <;> rcases spin_cases y.val j with hj|hj <;>
        simp_all
    let f (c : C) := spin c.val i * spin c.val j
    have he (c : C) : f (c+y) = -f c := by
      unfold f
      rw [Submodule.coe_add,spin_mul,spin_mul,mul_mul_mul_comm, hv,mul_neg_one]
    have hh : ∑ c : C, f (c+y) = ∑ c : C, f c := Equiv.sum_comp (Equiv.addRight y) f
    simp only [he,Finset.sum_neg_distrib] at hh
    change ∑ c : C, f c = 0
    linarith

theorem column_total (C : BCode) (s : Finset Ax) (i : Ax) :
    (∑ c : C, spin c.val i * blockSum s c.val) =
      (multiplicity C s i : ℝ) * Nat.card C := by
  simp only [blockSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [spin_corr,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

theorem pair_total (C : BCode) (s : Finset Ax) :
    (∑ c : C, blockSum s c.val ^ 2) = (pairCount C s:ℝ) * Nat.card C := by
  have he (c : C) : blockSum s c.val ^ 2 =
      ∑ i ∈ s, spin c.val i * blockSum s c.val := by
    rw [← Finset.sum_mul,sq]; rfl
  simp only [he]
  rw [Finset.sum_comm]
  simp only [column_total,← Finset.sum_mul,pairCount,Nat.cast_sum]

end
end Leech24.Frame
