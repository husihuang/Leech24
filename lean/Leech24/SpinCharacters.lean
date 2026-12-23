import Leech24.QuarterAdmissible

/-!
# Binary characters, coordinate blocks and signed Krawtchouk sums
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def bchar (s : Finset Ax) (c : Word) := ∏ i ∈ s, spin c i

def blockK (s : Finset Ax) (k : ℕ) (c : Word) :=
  ∑ t ∈ s.powersetCard k, bchar t c

theorem spin_cases (c : Word) (i : Ax) : spin c i = 1 ∨ spin c i = -1 := by
  rcases bits_cases c i with h|h <;> norm_num [spin,h]

theorem bchar_add (s : Finset Ax) (c d : Word) :
    bchar s (c+d) = bchar s c * bchar s d := by
  simp [bchar,spin_mul,Finset.prod_mul_distrib]

theorem bchar_zero (s : Finset Ax) : bchar s 0 = 1 := by simp [bchar,spin]

theorem bchar_sq (s : Finset Ax) (c : Word) : bchar s c ^ 2 = 1 := by
  rw [sq,← bchar_add,double_word,bchar_zero]

theorem bchar_cases (s : Finset Ax) (c : Word) : bchar s c = 1 ∨ bchar s c = -1 := by
  exact eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [bchar_sq,one_pow])

theorem blockK_zero (s : Finset Ax) (c : Word) : blockK s 0 c = 1 := by
  simp [blockK,bchar]

theorem blockK_empty (k : ℕ) (c : Word) : blockK ∅ (k+1) c = 0 := by
  have he : Finset.powersetCard (k+1) (∅ : Finset Ax) = ∅ := by
    ext t
    simp only [Finset.mem_powersetCard,Finset.subset_empty,Finset.notMem_empty,iff_false]
    rintro ⟨rfl,h⟩; simp at h
  rw [blockK,he,Finset.sum_empty]

theorem blockK_insert {s : Finset Ax} {i : Ax} (hi : i ∉ s) (k : ℕ) (c : Word) :
    blockK (insert i s) (k+1) c = blockK s (k+1) c + spin c i * blockK s k c := by
  have he : ∀ j, ∀ t ∈ s.powersetCard j, i ∉ t :=
    fun _ _ ht => Finset.notMem_mono (Finset.mem_powersetCard.mp ht).1 hi
  have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert i)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
    exact he _ _ ht (Finset.mem_insert_self _ _)
  have hn : Set.InjOn (fun t : Finset Ax => insert i t) (s.powersetCard k : Set (Finset Ax)) := by
    intro t ht u hu hh
    simpa [he _ _ ht,he _ _ hu] using congrArg (fun a : Finset Ax => a.erase i) hh
  rw [blockK,Finset.powersetCard_succ_insert hi,Finset.sum_union hd,Finset.sum_image hn,
    blockK,blockK,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  exact Finset.prod_insert (he _ _ ht)

theorem real_char_nonneg {X : Type*} [Fintype X] [AddCommGroup X] (f : X → ℝ)
    (h : ∀ x y, f (x+y) = f x*f y) : 0 ≤ ∑ x, f x := by
  by_cases ha : ∀ x, f x = 1
  · simp [ha]
  obtain ⟨y,hy⟩ := not_forall.mp ha
  have he : ∑ x, f (x+y) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight y) f
  simp_rw [h,← Finset.sum_mul] at he
  have hz : (∑ x, f x) * (f y-1) = 0 := by rw [mul_sub,mul_one,he,sub_self]
  exact le_of_eq ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hy)).symm

theorem blockK_shift (C : Submodule (ZMod 2) Word) (s : Finset Ax) (k : ℕ) (a : Word) :
    |∑ x : C, blockK s k (a+x.val)| ≤ ∑ x : C, blockK s k x.val := by
  unfold blockK
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have ht := real_char_nonneg (fun c : C => bchar i c.val)
    (fun x y => bchar_add i x.val y.val)
  simp only [bchar_add,← Finset.mul_sum,abs_mul,abs_of_nonneg ht]
  rcases bchar_cases i a with h|h <;> simp [h]

end
end Leech24.Frame
