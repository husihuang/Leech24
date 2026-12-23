import Leech24.EffectiveCode

/-!
# The dual code and the Fourier transform of a binary subspace
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C : BCode} {x y : Word} {s : Finset Ax}

theorem spin_eq_one {i : Ax} : spin x i = 1 ↔ x i = 0 := by
  rw [← bit_eq_zero]
  rcases bits_cases x i with h|h <;> norm_num [spin,h]

theorem char_meet (s : Finset Ax) (x : Word) :
    bchar s x = (-1:ℝ)^(supp x ∩ s).card := by
  have hh : ∏ i ∈ s, spin x i = ∏ i ∈ s, if i ∈ supp x then (-1:ℝ) else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases bits_cases x i with h|h <;> norm_num [spin,h]
  rw [bchar,hh,← Finset.prod_filter,Finset.prod_const]
  have he : s.filter (fun i => i ∈ supp x) = supp x ∩ s := by ext; simp [and_comm]
  rw [he]

theorem char_swap (x y : Word) : bchar (supp x) y = bchar (supp y) x := by
  rw [char_meet,char_meet,Finset.inter_comm]

theorem char_orth (hC : Golay C) (hx : x ∈ C) (hy : y ∈ C) : bchar (supp x) y = 1 := by
  have hh := hC.orth hy hx
  rw [meet_card] at hh
  rw [char_meet]
  exact (show Even (supp y ∩ supp x).card by rw [Nat.even_iff]; omega).neg_one_pow

def dualSum (C : BCode) (x : Word) := ∑ c : C, bchar (supp x) c.val

theorem dualSum_nonneg (C : BCode) (x : Word) : 0 ≤ dualSum C x :=
  real_char_nonneg _ (fun c d : C => bchar_add (supp x) c.val d.val)

theorem dualSum_mem (hC : Golay C) (hx : x ∈ C) : dualSum C x = 4096 := by
  have he (c : C) := char_orth hC hx c.property
  simp only [dualSum,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ← Nat.card_eq_fintype_card,hC.size]
  norm_num

theorem char_all (x : Word) :
    ∑ y : Word, bchar (supp x) y = if x=0 then 16777216 else 0 := by
  split
  next hx => simp [hx,bchar,Word,ZMod.card,Ax]
  next hx =>
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show supp x ≠ ∅ by rw [← supp_zero]; exact supp_inj.ne hx)
    let z := word {i}
    have hz : bchar (supp x) z = -1 := by
      rw [char_meet,show supp z = {i} from supp_word _,Finset.inter_eq_left.mpr
        (Finset.singleton_subset_iff.mpr hi),Finset.card_singleton,pow_one]
    have he : ∑ y, bchar (supp x) (y+z) = ∑ y, bchar (supp x) y :=
      Equiv.sum_comp (Equiv.addRight z) (bchar (supp x))
    simp only [bchar_add,hz,mul_neg_one,Finset.sum_neg_distrib] at he
    linarith

theorem dualSum_total (C : BCode) : ∑ x, dualSum C x = 16777216 := by
  unfold dualSum
  rw [Finset.sum_comm]
  have he (c : C) : ∑ x, bchar (supp x) c.val = if c=0 then 16777216 else 0 := by
    rw [Finset.sum_congr rfl (fun x _ => char_swap x c.val),char_all]
    simp
  simp only [he]
  simp

theorem dualSum_off (hC : Golay C) (hx : x ∉ C) : dualSum C x = 0 := by
  let j : C → Word := Subtype.val
  let s := Finset.univ.image j
  have hn : x ∉ s := by
    intro h
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
    exact hx c.property
  have he : ∑ y ∈ s, dualSum C y = 16777216 := by
    unfold s
    rw [Finset.sum_image (f := dualSum C)
      (show Set.InjOn j _ from Subtype.val_injective.injOn)]
    have ht (c : C) : dualSum C (j c) = 4096 := dualSum_mem hC c.property
    simp only [ht,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      ← Nat.card_eq_fintype_card,hC.size]
    norm_num
  have ht : ∑ y ∈ insert x s, dualSum C y ≤ ∑ y, dualSum C y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => dualSum_nonneg C y)
  rw [Finset.sum_insert hn,he,dualSum_total] at ht
  linarith [dualSum_nonneg C x]

end
end Leech24.Frame
