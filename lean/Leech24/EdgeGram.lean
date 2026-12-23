import Leech24.EdgeScale

/-!
# From the two normalized moments to the exact midpoint coefficients
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


structure EdgeMom where
  α : ℝ
  β : ℝ
  norm : 3/2*α + 11*β = 24/25
  lo : 0.1313766 ≤ α
  hi : α ≤ 0.1313767

namespace EdgeMom
variable (e : EdgeMom)

def k := 27*e.α/46 + 13*e.β
def c := (e.α + 24*e.β)/23
def j₀ := 25*e.β/23

theorem params : e.k - 48*e.c + 24*e.j₀ = -24/25 := by
  unfold k c j₀; linarith [e.norm]

theorem k_le : 0.011913 ≤ p*a*(e.k-0.9787) := by
  unfold p a k; linarith [e.norm,e.hi]

theorem c_le : e.c ≤ 0.0781 := by unfold c; linarith [e.norm,e.lo]
theorem j_ge : 0.0753 ≤ e.j₀ := by unfold j₀; linarith [e.norm,e.hi]
theorem beta_pos : 0 < e.β := by linarith [e.norm,e.hi]
theorem beta_le : e.β ≤ 0.0694 := by linarith [e.norm,e.lo]
theorem diff_pos : 0 < e.α-e.β := by linarith [e.beta_le,e.lo]
theorem cross_ge : 0.9289 ≤ e.α + 23*e.β/2 := by linarith [e.norm,e.hi]
theorem sq_le : (e.α-e.β)*2.915 + 2*e.β ≤ 2*0.161 := by linarith [e.norm,e.hi]

end EdgeMom

namespace Diagram
variable (P : Diagram) {i j : Node}

def eGram (i j k l : Node) :=
  (if l = k then (1:ℝ) else 0) - P.x k l + (1-P.x i j)/2 +
  (P.incident i j k + P.incident i j l)/2

theorem eGram_symm (i j k l : Node) : P.eGram i j k l = P.eGram i j l k := by
  unfold eGram
  simp only [P.symm k l,eq_comm (a := l) (b := k),add_comm (P.incident i j k)]

theorem eGram_diag (i j k : Node) :
    P.eGram i j k k = 1.5-P.x i j/2+P.incident i j k := by
  rw [eGram,P.diag,if_pos rfl]
  ring

theorem eGram_diag_le (h : i ≠ j) (k : Node) : P.eGram i j k k ≤ 2.915 := by
  rw [P.eGram_diag]
  linarith [P.nonneg i j,P.incident_le (k := k) h]

theorem rest_row (h : i ≠ j) (k : Node) :
    ∑ l ∈ rest i j, P.x k l = 1+P.h k-P.incident i j k := by
  rw [rest_sum h,sum_others,← P.row_full_x,P.h_eq,incident,P.symm i k,P.symm j k]
  ring

theorem eGram_row (h : i ≠ j) {k : Node} (hk : k ∈ rest i j) :
    ∑ l ∈ rest i j, P.eGram i j k l =
    23/2*(1-P.x i j+P.meanRay i j) + 25/2*P.incident i j k - P.h k := by
  unfold eGram
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',if_pos hk,P.rest_row h,← Finset.sum_div,← Finset.sum_div,Finset.sum_add_distrib,
    P.incident_sum h]
  simp only [Finset.sum_const,nsmul_eq_mul,rest_card h,Nat.cast_ofNat]
  ring

theorem eGram_trace (h : i ≠ j) :
    ∑ k ∈ rest i j, P.eGram i j k k = 23*(1.5-P.x i j/2+P.meanRay i j) := by
  simp only [P.eGram_diag,Finset.sum_add_distrib,P.incident_sum h,Finset.sum_const,
    nsmul_eq_mul,rest_card h,Nat.cast_ofNat]
  ring

theorem eGram_full (h : i ≠ j) :
    ∑ k ∈ rest i j, ∑ l ∈ rest i j, P.eGram i j k l =
      23*(23/2*(1-P.x i j)+24*P.meanRay i j) + 25*P.D+P.H i j := by
  rw [Finset.sum_congr rfl (fun _ hk => P.eGram_row h hk),Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,P.incident_sum h,rest_sum_all h P.h,
    P.av_h,Finset.sum_const,nsmul_eq_mul,rest_card h,Nat.cast_ofNat,H]
  ring

theorem midpoint_exact (h : i ≠ j) (e : EdgeMom) :
    second (rest i j) (e.α/23) (e.β/23) (P.eGram i j) =
      P.midRatio e.k e.c e.j₀ i j := by
  rw [second,P.eGram_trace h,P.eGram_full h]
  unfold midRatio EdgeMom.k EdgeMom.c EdgeMom.j₀ meanRay center δ
  linear_combination (25/24)*e.norm

end Diagram

end
end Leech24.Angle
