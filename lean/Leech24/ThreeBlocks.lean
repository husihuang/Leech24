import Leech24.BlockProfile

/-!
# From a partition of the coordinates to a triple of weights
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

structure Parts where
  A : Finset Ax
  B : Finset Ax
  C : Finset Ax
  ab : Disjoint A B
  abc : Disjoint (A ∪ B) C
  all : A ∪ B ∪ C = Finset.univ

namespace Parts

variable (D : Parts)

def sizes : Trip := (D.A.card,D.B.card,D.C.card)
def weights (c : Word) : Trip := (width c D.A,width c D.B,width c D.C)

theorem sizes_sum : size3 D.sizes = 24 := by
  change D.A.card + D.B.card + D.C.card = 24
  rw [← Finset.card_union_of_disjoint D.ab,← Finset.card_union_of_disjoint D.abc,D.all]
  simp [Ax]

theorem weights_sum (c : Word) : size3 (D.weights c) = (supp c).card := by
  rw [size3,weights]
  change width c D.A + width c D.B + width c D.C = _
  rw [← width_union D.ab,← width_union D.abc,D.all]
  simp [width]

theorem weights_zero : D.weights 0 = (0,0,0) := by simp [weights,width]

def labels (p : ℤ) (i : Ax) := if i ∈ D.A then shiftLabel p else
  if i ∈ D.B then shiftLabel p+1 else shiftLabel p+2

theorem grouped_eq (p k : ℤ) (c : Word) :
    grouped p k D.sizes (D.weights c) = overSet p (baseVec p k (D.labels p) c) Finset.univ := by
  have ha (i) (hi : i ∈ D.A) : D.labels p i = shiftLabel p := if_pos hi
  have hb (i) (hi : i ∈ D.B) : D.labels p i = shiftLabel p + 1 := by
    simp only [labels,if_neg (Finset.disjoint_right.mp D.ab hi),if_pos hi]
  have hc (i) (hi : i ∈ D.C) : D.labels p i = shiftLabel p + 2 := by
    have hh := Finset.disjoint_right.mp D.abc hi
    rw [Finset.mem_union,not_or] at hh
    simp only [labels,if_neg hh.1,if_neg hh.2]
  simp only [grouped,sizes,weights,blockProfile_eq ha,blockProfile_eq hb,blockProfile_eq hc,
    merge_union D.ab,merge_union D.abc,D.all]

end Parts

end
end Leech24.Frame
