import Leech24.ThreeTerms

/-!
# Exact extraction of a lift count from two integer products
-/
namespace Leech24.Ternary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Counting
variable {p s d : ℕ} {h k : ℤ} {a b r z : ZVec} {N : Submodule ℤ Space} {c : code N}

def digit (p : ℕ) (b : ZVec) (h : ℤ) (d : ℕ) :=
  parityCount p d (tag b h) (base b) / exponent d % Counting.radix

theorem short_cost (p : ℕ) (b : ZVec) (u : Choice) :
    good p (Counting.cost p (base b) u) (base b) u := by
  intro i
  exact single_le_sum (f := fun i => extra p (base b i) (u i))
    (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem choice_size : Fintype.card Choice < Counting.radix := by
  rw [Fintype.card_fun]
  simp only [Ax,Fintype.card_fin,Counting.radix]
  decide

theorem count_digit (hp : family p) (hs : s ≤ cutoff p) (hb : 2 ∣ tot b)
    (hd : floorSq p (base b) + 8*p*d = 4*s) (h : ℤ) :
    (lifts p b h s).ncard = digit p b h d := by
  let S := univ.filter fun u : Choice =>
    2 ∣ tot (translate p (base b) u) - tag b h ∧ good p d (base b) u
  let T := S.filter fun u => Counting.cost p (base b) u = d
  have hS : S.card < Counting.radix := lt_of_le_of_lt (card_le_univ S) choice_size
  have hT : (T : Set Choice) = {u | valid p b h d u} := by
    ext u
    simp only [T,S,mem_coe,mem_filter,mem_univ,true_and,Set.mem_setOf_eq,valid]
    exact ⟨fun ht => ⟨ht.1.1,ht.2⟩,fun ht => ⟨⟨ht.1,ht.2 ▸ short_cost p b u⟩,ht.2⟩⟩
  have he := lifting hp hs hb hd h
  symm
  rw [digit,exp_eq,parity_eval]
  unfold parityWeight
  rw [← sum_filter,carry_free _ _ _ hS]
  change T.card = _
  rw [← Set.ncard_coe_finset,hT,← he.image_eq,Set.ncard_image_of_injOn he.injOn]

end
end Leech24.Ternary
