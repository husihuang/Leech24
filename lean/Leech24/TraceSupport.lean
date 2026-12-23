import Leech24.PartialTrace

/-!
# At most one nonzero summand in every contracted component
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

open Function
variable [DecidableEq I] {s : Finset I}

omit [DecidableEq I] in
theorem distinct_freq (hd : Injective c) (i : Ax) : freq c i ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact hd ((mem_positions.mp ha).trans (mem_positions.mp hb).symm)

omit [DecidableEq I] in
theorem two_sum_freq (c : I → Ax) (he : i ≠ j) (hi : i ∈ labels c) (hj : j ∈ labels c) :
    freq c i + freq c j ≤ Fintype.card I := by
  have h : ({i,j} : Finset Ax) ⊆ labels c := insert_subset hi (singleton_subset_iff.mpr hj)
  have hx := sum_le_sum_of_subset_of_nonneg (f := freq c) h (fun _ _ _ => Nat.zero_le _)
  rwa [sum_pair he,sum_freq] at hx

omit [DecidableEq I] in
theorem Reduced.thick (hr : Reduced R) (hn : Fintype.card I ≤ 8)
    (hc : entry R c ≠ 0) (ht : 2 ≤ freq c i) : 4 ≤ freq c i := by
  have hi := freq_pos.mp (show 0 < freq c i by omega)
  rcases hr.1.sign hn hc with hd|ho
  · have ne : freq c i ≠ 2 := by
      obtain ⟨a,rfl⟩ := mem_labels.mp hi
      exact fun he => hc (hr.vanish hn hd (Or.inr ⟨a,he⟩))
    obtain ⟨n,h⟩ := hd i hi
    omega
  have := distinct_freq ho.1 i
  omega

variable {v : ↥(sᶜ) → Ax}

theorem Reduced.present (hr : Reduced R) (hn : Fintype.card I ≤ 8)
    (hs : s.card = 2) (hc : entry R (fill s v i) ≠ 0) : 2 ≤ freq v i := by
  have he := hr.thick hn hc (i := i) (by rw [fill_freq,if_pos rfl,hs]; omega)
  rw [fill_freq,if_pos rfl,hs] at he
  omega

theorem Reduced.only (hr : Reduced R) (hn : Fintype.card I ≤ 8) (hs : s.card = 2)
    (hc : entry R (fill s v i) ≠ 0) (hd : entry R (fill s v j) ≠ 0) : i = j := by
  by_contra h
  have hi := hr.present hn hs hc
  have hj := hr.present hn hs hd
  have ha := hr.thick hn hc (i := j) (by simpa [fill_freq,h] using hj)
  have hb := hr.thick hn hd (i := i) (by simpa [fill_freq,(Ne.symm h)] using hi)
  simp only [fill_freq,if_neg h,if_neg (Ne.symm h),add_zero] at ha hb
  have hu := two_sum_freq v h (freq_pos.mp (by omega)) (freq_pos.mp (by omega))
  rw [Fintype.card_coe,card_compl] at hu
  omega

end
end Leech24.Symmetry
