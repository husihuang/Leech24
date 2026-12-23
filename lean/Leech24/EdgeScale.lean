import Leech24.VertexA3
import Leech24.Signs

/-!
# The 23 positive edge scaling factors and their product
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
variable (P : Diagram) {i j : Node}

def incident (i j l : Node) := P.x i l + P.x j l
def meanRay (i j : Node) := P.center i j / 23 + 1/12
def eScale (i j k : Node) := 1-0.36*P.ell i j k
def eProd (i j : Node) := ∏ k ∈ rest i j, P.eScale i j k

theorem incident_nonneg (i j k : Node) : 0 ≤ P.incident i j k :=
  add_nonneg (P.nonneg _ _) (P.nonneg _ _)

theorem incident_le {k : Node} (h : i ≠ j) :
    P.incident i j k ≤ 1.415 := by
  have he : P.x k i ^ 2 + P.x k j ^ 2 ≤ 1 := by
    have hl := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j} : Finset Node))
      (f := fun l => P.x k l^2) (fun l _ _ => sq_nonneg _)
    rw [Finset.sum_pair h] at hl
    exact hl.trans (P.row_sq k)
  unfold incident
  rw [P.symm i k,P.symm j k]
  nlinarith [sq_nonneg (P.x k i - P.x k j)]

theorem ell_eq (i j k : Node) : P.ell i j k = P.incident i j k - P.meanRay i j := by
  unfold ell incident meanRay ray; ring

theorem incident_sum (h : i ≠ j) :
    ∑ k ∈ rest i j, P.incident i j k = 23*P.meanRay i j := by
  have he := P.ell_sum h
  simp only [P.ell_eq,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,rest_card h,
    Nat.cast_ofNat] at he
  linarith

theorem ell_le (h : i ≠ j) (k : Node) : 0.36*P.ell i j k ≤ 0.5094 := by
  have hs := Finset.sum_nonneg (s := rest i j) fun k _ => P.incident_nonneg i j k
  rw [P.incident_sum h] at hs
  rw [P.ell_eq]
  linarith [P.incident_le (k := k) h]

theorem eScale_pos (h : i ≠ j) (k : Node) : 0 < P.eScale i j k := by
  unfold eScale
  linarith [P.ell_le h k]

theorem eProd_pos (h : i ≠ j) : 0 < P.eProd i j :=
  Finset.prod_pos fun k _ => P.eScale_pos h k

theorem energy_nonneg (i j : Node) : 0 ≤ P.energy i j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem eProd_log (h : i ≠ j) :
    -(0.783*0.36^2)*P.energy i j ≤ Real.log (P.eProd i j) := by
  rw [eProd,Real.log_prod _ _ (fun k _ => (P.eScale_pos h k).ne')]
  have hl k : (-0.36)*P.ell i j k - (0.783*0.36^2)*P.ell i j k^2 ≤
      Real.log (P.eScale i j k) := by
    unfold eScale; linarith [LogBounds.volume_log (P.ell_le h k)]
  have hh := Finset.sum_le_sum (s := rest i j) fun k _ => hl k
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,P.ell_sum h] at hh
  unfold energy
  linarith

theorem V_pos (i j : Node) : 0 < P.V i j := (by norm_num : (0:ℝ) < 0.056).trans (P.signs i j).2.1

theorem volume_term (h : i ≠ j) :
    P.U i j * (-(1.06*0.783*0.36^2)*P.energy i j) ≤
      P.V i j * Real.log (P.eProd i j) := by
  have h₁ := mul_le_mul_of_nonneg_left (P.eProd_log h) (P.V_pos i j).le
  have h₂ := mul_le_mul_of_nonneg_right (P.signs i j).2.2.le (P.energy_nonneg i j)
  linarith

end Diagram

end
end Leech24.Angle
