import Leech24.TurnLifts
import Leech24.ThreeBlocks

/-!
# Transport of all columns under the change of generator in B.9.3
-/
namespace Leech24.Ternary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Counting
variable {p s d : ℕ} {h k : ℤ} {a b r z : ZVec} {N : Submodule ℤ Space} {c : code N}

def rotate (D : Parts) : Parts :=
  ⟨D.C,D.A,D.B,Disjoint.mono_right subset_union_left D.abc.symm,
    disjoint_union_left.mpr ⟨Disjoint.mono_right subset_union_right D.abc.symm,D.ab⟩,
    by rw [union_assoc,union_comm D.C,D.all]⟩

theorem rotated (D : Parts) (w : Word) :
    (rotate D).sizes = (D.C.card,D.A.card,D.B.card) ∧
    (rotate D).weights w = (width w D.C,width w D.A,width w D.B) := ⟨rfl,rfl⟩

theorem width_int (w : Word) (σ : Finset Ax) :
    (width w σ:ℤ) = ∑ i ∈ σ, bits w i := by
  have he := meet_card w (word σ)
  rw [supp_word,← width] at he
  have hv (i : Ax) : bits (word σ) i = if i ∈ σ then 1 else 0 := by
    rw [← mask_supp,supp_word,mask_at]
  rw [← he,meet,dot]
  simp only [hv,mul_ite,mul_one,mul_zero,← sum_filter]
  simp

theorem sum_bits (D : Parts) (w : Word) (k : ℤ) :
    2 ∣ (∑ i ∈ D.B ∪ D.C, residue 7 (2*k) (D.labels 7) w i) -
      (width w D.B:ℤ) - (width w D.C:ℤ) := by
  rw [sub_sub,← Int.natCast_add,← width_union (Disjoint.mono_left subset_union_right D.abc),
    width_int,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [residue]
  exact ⟨2*k*D.labels 7 i+3*bits w i,by ring⟩

theorem rotate_residue (D : Parts) (w : Word) (k : ℤ) (i : Ax) :
    2*((7:ℕ):ℤ) ∣ reverseSigns (D.B ∪ D.C) (residue 7 (2*k) (D.labels 7) w) i -
      residue 7 k ((rotate D).labels 7) w i := by
  have ha := mem_univ i
  rw [← D.all,mem_union,mem_union] at ha
  rcases ha with (hi|hi)|hi
  · have hb := disjoint_left.mp D.ab hi
    have he := disjoint_left.mp D.abc (mem_union.mpr (Or.inl hi))
    simp [reverseSigns,Frame.turn,residue,Parts.labels,rotate,shiftLabel,hi,hb,he]
    omega
  · have hb := disjoint_left.mp D.ab.symm hi
    have he := disjoint_left.mp D.abc (mem_union.mpr (Or.inr hi))
    simp [reverseSigns,Frame.turn,residue,Parts.labels,rotate,shiftLabel,hi,hb,he]
    omega
  have he := disjoint_left.mp D.abc.symm hi
  have hb : i ∉ D.A := fun h => he (mem_union.mpr (Or.inl h))
  have hc : i ∉ D.B := fun h => he (mem_union.mpr (Or.inr h))
  simp [reverseSigns,Frame.turn,residue,Parts.labels,rotate,shiftLabel,hi,hb,hc]
  omega

theorem rotation (D : Parts) (w : Word) (k h h' : ℤ)
    (he : 2 ∣ h'-h-(width w D.B:ℤ)-(width w D.C:ℤ)) (s : ℕ) :
    (lifts 7 (residue 7 k ((rotate D).labels 7) w) h' s).ncard =
    (lifts 7 (residue 7 (2*k) (D.labels 7) w) h s).ncard := by
  apply counts_turn (rotate_residue D w k)
  have hh := sum_bits D w k
  omega

theorem opposite (hp : family p) (r : ZVec) (w : Word) (k h : ℤ) (s : ℕ) :
    (lifts p (residue p (p-k) r w) h s).ncard = (lifts p (residue p k r w) h s).ncard := by
  have ht : ∀ i, 2*(p:ℤ) ∣ reverseSigns univ (residue p k r w) i - residue p (p-k) r w i := by
    intro i
    rw [reverseSigns,Frame.turn,if_pos (mem_univ i),residue,residue]
    exact ⟨-r i-bits w i,by ring⟩
  have hd (l : ℤ) (i : Ax) : 2 ∣ residue p l r w i - bits w i := by
    obtain ⟨t,ht⟩ := (small hp).odd
    rw [residue]
    exact ⟨l*r i+t*bits w i,by linear_combination bits w i*ht⟩
  by_cases hw : 2 ∣ wt w
  · apply counts_turn ht
    have hh : 2 ∣ ∑ i, residue p k r w i := by
      have hz : 2 ∣ (∑ i, residue p k r w i) - wt w := by
        rw [wt,tot_eq,← sum_sub_distrib]
        apply dvd_sum
        intro i _
        exact hd k i
      omega
    omega
  have hz (l : ℤ) : lifts p (residue p l r w) h s = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨ha,ht',_⟩
    have hn : 2 ∣ tot a - wt w := by
      rw [wt,tot_eq,tot_eq,← sum_sub_distrib]
      apply dvd_sum
      intro i _
      have hx : 2 ∣ a i - residue p l r w i := dvd_trans (dvd_mul_right _ _) (ha i)
      exact (sub_add_sub_cancel (a i) (residue p l r w i) (bits w i)) ▸ dvd_add hx (hd l i)
    omega
  rw [hz,hz]

end
end Leech24.Ternary
