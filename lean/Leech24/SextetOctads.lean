import Leech24.BlockLabels
import Leech24.SignRule

/-!
# Every union of two distinct tetrads is an octad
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

def tile (b : Fin 6) := univ.filter (fun i => tetrad i = b)

@[simp] theorem mem_tile {b : Fin 6} : i ∈ tile b ↔ tetrad i = b := by simp [tile]

theorem tile_size : ∀ b, (tile b).card = 4 := by decide +kernel

theorem tile_disjoint {u v : Fin 6} (h : u ≠ v) : Disjoint (tile u) (tile v) := by
  exact disjoint_left.mpr fun _ hi hj => h ((mem_tile.mp hi).symm.trans (mem_tile.mp hj))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem pair_check : ∀ u v, u ≠ v → ∀ i,
    gen (left (word (tile u ∪ tile v))) i = word (tile u ∪ tile v) i := by decide +kernel

theorem tile_pair {u v : Fin 6} (h : u ≠ v) :
    Marked polynomialCode (tile u ∪ tile v) := by
  refine ⟨polynomial_golay,?_,?_⟩
  · rw [polynomial_eq]
    exact ⟨_,funext (pair_check _ _ h)⟩
  rw [card_union_of_disjoint (tile_disjoint h),tile_size,tile_size]

theorem overlap {A B : Finset Ax} (h : Marked polynomialCode A) (k : Marked polynomialCode B)
    (hl : 5 ≤ (A ∩ B).card) : A = B := by
  have he := wt_add (word A) (word B)
  rw [meet_card,wt_card,wt_card,wt_card,supp_word,supp_word,h.eight,k.eight] at he
  have hz : word A + word B = 0 := by
    by_contra hn
    have hb := h.toGolay.eight_le (polynomialCode.add_mem h.oct k.oct) hn
    omega
  simpa only [supp_word] using congrArg supp (add_inj_zero.mp hz)

end
end Leech24.Symmetry
