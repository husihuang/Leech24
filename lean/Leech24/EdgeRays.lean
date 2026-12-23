import Leech24.EdgeSquares

/-!
# Centering the 23 rays and retaining the nonnegative remainder M
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


def rest (i j : Node) := (others i).erase j

variable {i j : Node}

theorem mem_rest {k : Node} : k ∈ rest i j ↔ k ≠ j ∧ k ≠ i := by
  simp [rest]

theorem rest_card (h : i ≠ j) : (rest i j).card = 23 := by
  rw [rest,Finset.card_erase_of_mem (mem_others.mpr h.symm),card_others]

theorem rest_swap (i j : Node) : rest i j = rest j i := by
  ext k
  rw [mem_rest,mem_rest,and_comm]

theorem rest_sum (h : i ≠ j) (f : Nodes) :
    ∑ k ∈ rest i j, f k = (∑ k ∈ others i, f k) - f j :=
  eq_sub_of_add_eq (Finset.sum_erase_add _ _ (mem_others.mpr h.symm))

theorem rest_sum_all (h : i ≠ j) (f : Nodes) :
    ∑ k ∈ rest i j, f k = 25 * av f - (f i + f j) := by
  rw [rest_sum h]
  have he : ∑ k ∈ others i, f k = (∑ k, f k) - f i :=
    eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))
  rw [he,av]
  ring

theorem rest_pair (h : i ≠ j) (f : Edges) :
    ∑ k ∈ rest i j, (f i k + f j k) = (row f i - f i j) + (row f j - f j i) := by
  rw [Finset.sum_add_distrib, rest_sum h (f i), rest_swap i j, rest_sum h.symm (f j)]
  rfl

theorem edgeL_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    edgeL x + edgeL y ≤ (x+y-1/12)^2 := by
  unfold edgeL
  rcases le_total (x-1/12) 0 with ha | ha <;> rcases le_total (y-1/12) 0 with hb | hb
  · rw [max_eq_left ha,max_eq_left hb]; nlinarith [sq_nonneg (x+y-1/12)]
  · rw [max_eq_left ha,max_eq_right hb]; nlinarith
  · rw [max_eq_right ha,max_eq_left hb]; nlinarith
  · rw [max_eq_right ha,max_eq_right hb]; nlinarith

namespace Diagram
variable (P : Diagram)

def ray (i j k : Node) := P.x i k + P.x j k - 1/12
def center (i j : Node) := P.H i j - 2 * P.δ i j
def ell (i j k : Node) := P.ray i j k - P.center i j/23
def energy (i j : Node) := ∑ k ∈ rest i j, P.ell i j k ^ 2
def M (i j : Node) :=
  ∑ k ∈ rest i j, (P.ray i j k ^ 2 - (P.L i k + P.L j k))
def twoRows (i j : Node) := ∑ k ∈ rest i j, (P.L i k + P.L j k)

theorem M_nonneg (i j : Node) : 0 ≤ P.M i j :=
  Finset.sum_nonneg fun k _ => sub_nonneg.mpr (edgeL_pair (P.nonneg i k) (P.nonneg j k))

theorem M_mean : 0 ≤ ea (fun i j => P.U i j * P.M i j) :=
  ea_nonneg fun i j _ => mul_nonneg (P.U_pos i j).le (P.M_nonneg i j)

theorem ray_sum (hij : i ≠ j) : ∑ k ∈ rest i j, P.ray i j k = P.center i j := by
  unfold ray center H δ
  rw [Finset.sum_sub_distrib,rest_pair hij P.x,Finset.sum_const,rest_card hij,nsmul_eq_mul,
    Nat.cast_ofNat,P.h_eq,P.h_eq,P.symm j i]
  ring

theorem ell_sum (hij : i ≠ j) : ∑ k ∈ rest i j, P.ell i j k = 0 := by
  unfold ell
  rw [Finset.sum_sub_distrib,P.ray_sum hij,Finset.sum_const,rest_card hij,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem energy_eq (hij : i ≠ j) : P.energy i j =
    P.M i j + P.twoRows i j - P.center i j^2/23 := by
  unfold energy M twoRows
  rw [Finset.sum_sub_distrib,sub_add_cancel]
  have he k : P.ell i j k ^ 2 = P.ray i j k^2 -
    (2*P.center i j/23)*P.ray i j k + (P.center i j/23)^2 := by unfold ell; ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,rest_card hij,
    nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,P.ray_sum hij]
  ring

theorem twoRows_eq (hij : i ≠ j) :
    P.twoRows i j = row P.L i + row P.L j - 2*P.L i j := by
  unfold twoRows
  rw [rest_pair hij P.L,P.L_symm j i]
  ring

end Diagram

end
end Leech24.Angle
