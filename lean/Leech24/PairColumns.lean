import Leech24.TruthColumns
import Leech24.CycleGraph

/-!
# Encoding the two supports as a row of a Boolean table
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

def flag (N k : ℕ) (b : Bool) (z : ℤ) :=
  if 0 < z then if b then col N k else col N k ^^^ full N
  else full N

def block (b : Bool) (x y : Fin n → ℤ) : ℕ :=
  meetBits (2*n) ((List.finRange n).map fun i =>
    flag (2*n) i.val b (x i) &&& flag (2*n) (n+i.val) b (y i))

theorem flag_ok {N k j : ℕ} {b : Bool} {z : ℤ}
    (hj : j < 2^N) (hz : 0 < z) (he : (flag N k b z).testBit j = true) :
    (col N k).testBit j = b := by
  cases b <;> simp [flag,hz,full_ok,hj] at he ⊢ <;> exact he

omit [NeZero n] in
theorem block_ok {b : Bool} {x y : Fin n → ℤ} {j : ℕ} (hj : j < 2^(2*n))
    (he : (block b x y).testBit j = true) (i : Fin n) :
    (0 < x i → (col (2*n) i.val).testBit j = b) ∧
    (0 < y i → (col (2*n) (n+i.val)).testBit j = b) := by
  have hh := meet_ok _ _ _ he _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  rw [Nat.testBit_and,Bool.and_eq_true] at hh
  exact ⟨fun h => flag_ok hj h hh.1,fun h => flag_ok hj h hh.2⟩

omit [NeZero n] in
theorem pair_row (p u : Fin n → ℝ) :
    ∃ j < 2^(2*n), (∀ i : Fin n, (col (2*n) i.val).testBit j = true ↔ 0 < p i) ∧
      (∀ i : Fin n, (col (2*n) (n+i.val)).testBit j = true ↔ 0 < u i) := by
  let P := fun k => if h : k < n then 0 < p ⟨k,h⟩
    else if h' : k-n < n then 0 < u ⟨k-n,h'⟩ else False
  obtain ⟨j,hj,hh⟩ := row_exists (2*n) P
  refine ⟨j,hj,fun i => ?_,fun i => ?_⟩
  · rw [hh _ (by omega)]
    simp [P,i.isLt]
  rw [hh _ (by omega)]
  simp [P,i.isLt]

theorem read_table {ι : Type*} {N j : ℕ} (xs : List ι) (f : ι → ℕ)
    (he : joinBits (xs.map f) = full N) (hj : j < 2^N) :
    ∃ x ∈ xs, Nat.testBit (f x) j = true := by
  obtain ⟨m,hm,hh⟩ := join_ok j _ (by rw [he,full_ok]; exact decide_eq_true hj)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  exact ⟨x,hx,hh⟩

end
end Leech24.Cycles
