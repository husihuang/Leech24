import Leech24.AngleMean

/-!
# The simplex statistics in (A1)

Any 25 sites in the closed unit ball with pairwise squared distance
at least two give such a diagram after translating the center to zero.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


structure Diagram where
  x : Edges
  symm : ∀ i j, x i j = x j i
  diag : ∀ i, x i i = 0
  nonneg : ∀ i j, 0 ≤ x i j
  bound : ∀ u, |form x u u| ≤ sqSum u

namespace Diagram

def ofSites {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : Node → V) (hr : ∀ i, q (w i) ≤ 1)
    (hm : ∀ i j, i ≠ j → 2 ≤ q (w i-w j)) : Diagram where
  x := edgeMatrix w
  symm := edge_symm w
  diag := fun _ => if_pos rfl
  nonneg := edge_nonneg hm
  bound := contraction hr hm

variable (P : Diagram)

def h (i : Node) := row P.x i - 1
def D := -av P.h
def H₂ := av fun i => P.h i ^ 2
def H₃ := av fun i => P.h i ^ 3
def δ (i j : Node) := P.x i j - 1/24
def Z := ea fun i j => P.δ i j ^ 2
def hXh := form P.x P.h P.h / 25
def H (i j : Node) := P.h i + P.h j

theorem H₂_nonneg : 0 ≤ P.H₂ := av_nonneg fun _ => sq_nonneg _
theorem Z_nonneg : 0 ≤ P.Z := ea_nonneg fun _ _ _ => sq_nonneg _
theorem hXh_le : P.hXh ≤ P.H₂ :=
  div_le_div_of_nonneg_right (abs_le.mp (P.bound P.h)).2 (by norm_num)

theorem h_eq (i : Node) : row P.x i = 1 + P.h i := by unfold h; ring
theorem δ_symm (i j : Node) : P.δ i j = P.δ j i := by rw [δ,P.symm,δ]
theorem H_symm (i j : Node) : P.H i j = P.H j i := add_comm _ _

theorem row_δ (i : Node) : row P.δ i = P.h i := by
  unfold δ h
  rw [row_sub P.x (fun _ _ => 1/24),row_const]
  norm_num

theorem row_full_x (i : Node) : row P.x i = ∑ j, P.x i j := by
  rw [row_off,P.diag,sub_zero]

theorem row_sq (i : Node) : ∑ j, P.x i j ^ 2 ≤ 1 := by
  let e : Nodes := fun j => if j = i then 1 else 0
  have he : applyMat P.x e = P.x i := by
    ext j
    simp [applyMat,e,P.symm j i]
  have hh := apply_sq P.symm P.bound e
  rw [he] at hh
  have hs : sqSum e = 1 := by simp [e,sqSum,ite_pow]
  exact hh.trans_eq hs

theorem row_sq_off (i : Node) : ∑ j ∈ others i, P.x i j ^ 2 ≤ 1 := by
  change row (fun i j => P.x i j ^ 2) i ≤ _
  rw [row_off,P.diag]
  norm_num
  exact P.row_sq i

theorem x_le (i j : Node) : P.x i j ≤ 1 := by
  have he := Finset.single_le_sum (s := Finset.univ) (f := fun k => P.x i k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [P.row_sq i]

theorem h_bounds (i : Node) : -1 ≤ P.h i ∧ P.h i ≤ 3.9 := by
  have hn : 0 ≤ row P.x i := Finset.sum_nonneg fun j _ => P.nonneg i j
  have hc := sq_sum_le_card_mul_sum_sq (s := others i) (f := P.x i)
  rw [card_others,Nat.cast_ofNat] at hc
  have hu : (row P.x i)^2 ≤ 24 := by
    exact hc.trans (by linarith [P.row_sq_off i])
  unfold h
  constructor <;> nlinarith

theorem H₃_le : P.H₃ ≤ 3.9 * P.H₂ := by
  rw [H₃,H₂,← av_mul]
  refine av_mono fun i => ?_
  nlinarith [mul_le_mul_of_nonneg_right (P.h_bounds i).2 (sq_nonneg (P.h i))]

theorem row_norm : av (fun i => (1 + P.h i)^2) ≤ 1 := by
  let u : Nodes := fun _ => 1
  have he : applyMat P.x u = fun i => 1 + P.h i := by
    ext i
    rw [← P.h_eq,P.row_full_x]
    simp [applyMat,u]
  have hh := apply_sq P.symm P.bound u
  rw [he] at hh
  have hs : sqSum u = 25 := by simp [u,sqSum,Node]
  rw [av,div_le_iff₀ (by norm_num : (0:ℝ) < 25),one_mul]
  exact hh.trans_eq hs

theorem av_h : av P.h = -P.D := by simp [D]

theorem H₂_le : P.H₂ ≤ 2*P.D := by
  have hb := P.row_norm
  have hf : (fun i => (1 + P.h i)^2) = fun i => 1 + 2 * P.h i + P.h i ^ 2 := by
    funext; ring
  rw [hf,av_add,av_add,av_const,av_mul,P.av_h] at hb
  unfold H₂
  linarith

theorem D_nonneg : 0 ≤ P.D := by linarith [P.H₂_le,P.H₂_nonneg]

theorem D_le : P.D ≤ 1 := by
  have h₁ : av (fun _ => -1) ≤ av P.h := av_mono fun i => (P.h_bounds i).1
  rw [av_const,P.av_h] at h₁
  linarith

theorem ea_δ : ea P.δ = -P.D / 24 := by
  rw [ea,show row P.δ = P.h from funext P.row_δ,P.av_h]

theorem δ_h : ea (fun i j => P.h i * P.δ i j) = P.H₂ / 24 := by
  rw [ea_row]
  simp only [P.row_δ,H₂,sq]

theorem δ_H : ea (fun i j => P.δ i j * P.H i j) = P.H₂ / 12 := by
  let f : Edges := fun i j => P.h i * P.δ i j
  have he : (fun i j => P.δ i j * P.H i j) = fun i j => f i j + f j i := by
    funext i j
    simp only [f,H]
    rw [P.δ_symm j i]
    ring
  rw [he,ea_add,ea_swap f,show ea f = _ from P.δ_h]
  ring

end Diagram

end
end Leech24.Angle
