import Leech24.GolaySplit

/-!
# Minimum distance from row and column weights, without a word enumeration
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Standard
open Matrix
open scoped Matrix

def singleton (i : Idx) : Block := Pi.single i 1

theorem block_decomp (x : Block) : x = ∑ i ∈ blockSupp x, singleton i := by
  ext j
  have he : ∀ t : ZMod 2, t = if t ≠ 0 then 1 else 0 := by decide
  simpa [singleton,Finset.sum_apply,Pi.single_apply,blockSupp] using he (x j)

theorem mass_singleton (i : Idx) : mass (singleton i) = 1 := by
  have h : blockSupp (singleton i) = {i} := by
    ext j
    by_cases hj : j = i <;> simp [blockSupp,singleton,Pi.single_apply,hj]
  rw [mass,h,Finset.card_singleton]

theorem mass_zero {x : Block} (h : mass x = 0) : x = 0 := by
  have he := Finset.card_eq_zero.mp h
  exact (block_decomp x).trans (by rw [he,Finset.sum_empty])

theorem mass_one {x : Block} (h : mass x = 1) : ∃ i, x = singleton i := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  exact ⟨i,(block_decomp x).trans (by rw [hi,Finset.sum_singleton])⟩

theorem mass_two {x : Block} (h : mass x = 2) :
    ∃ i j, i ≠ j ∧ x = singleton i + singleton j := by
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp h
  exact ⟨i,j,hij,(block_decomp x).trans (by rw [he,Finset.sum_pair hij])⟩

theorem gen_row (i : Idx) : wt (gen (singleton i)) = 8 := by
  rw [wt_split,left_gen,right_gen,mass_singleton,singleton,single_one_vecMul,row_size]
  norm_num

theorem doubly_sum (s : Finset Idx) :
    4 ∣ wt (gen (∑ i ∈ s, singleton i)) := by
  induction s using Finset.induction_on with
  | empty => simp [wt]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,map_add]
    let x := ∑ j ∈ s, singleton j
    have he := wt_add (gen (singleton i)) (gen x)
    rw [gen_row] at he
    have ht := orth (singleton i) x
    change 4 ∣ wt (gen x) at ih
    change 4 ∣ wt (gen (singleton i) + gen x)
    omega

theorem star_doubly (x : Block) : 4 ∣ wt (gen x) := by
  rw [block_decomp x]
  exact doubly_sum _

theorem inverse_vec (x : Block) : (x ᵥ* mat) ᵥ* matᵀ = x := by
  rw [vecMul_vecMul,inverse,vecMul_one]

theorem star_dist (x : Block) (hne : gen x ≠ 0) : 8 ≤ wt (gen x) := by
  have hn : x ≠ 0 := fun h => hne (by rw [h,map_zero])
  have hu := wt_split (gen x)
  rw [left_gen,right_gen] at hu
  have h₀ : mass x ≠ 0 := fun h => hn (mass_zero h)
  have h₁ : mass (x ᵥ* mat) ≠ 0 := by
    intro h
    have he := inverse_vec x
    rw [mass_zero h,zero_vecMul] at he
    exact hn he.symm
  by_cases ha : mass x = 1
  · obtain ⟨i,rfl⟩ := mass_one ha
    exact (gen_row i).ge
  by_cases hb : mass (x ᵥ* mat) = 1
  · obtain ⟨i,hi⟩ := mass_one hb
    have hh := inverse_vec x
    rw [hi,singleton,single_one_vecMul] at hh
    have hv : mass x = 7 := (congrArg mass hh.symm).trans (col_size i)
    omega
  by_cases hc : mass x = 2
  · obtain ⟨i,j,hij,he⟩ := mass_two hc
    have hf := two_rows i j hij
    have hv : 6 ≤ mass (x ᵥ* mat) := by
      rw [he,add_vecMul,singleton,singleton,single_one_vecMul,single_one_vecMul]; exact hf
    omega
  have := star_doubly x
  omega

theorem star_size : Nat.card starCode = 4096 := by
  rw [show Nat.card starCode = Nat.card Block from
    (Nat.card_congr (LinearEquiv.ofInjective gen gen_inj).toEquiv).symm]
  simp [Block,Idx,Nat.card_eq_fintype_card,ZMod.card]

theorem star_golay : Golay starCode where
  one := star_one
  doubly := by rintro _ ⟨x,rfl⟩; exact star_doubly x
  dist := by rintro _ ⟨x,rfl⟩; exact star_dist x
  size := star_size

end Standard

end
end Leech24.Frame
