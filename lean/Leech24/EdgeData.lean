import Leech24.Diagram

/-!
# The actual edge parameters of Appendix A.4

These are functions of the squared-length parameter x. The diagonal
values of the corresponding arrays are ignored in all edge means.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


def p : ℝ := 23/2
def m : ℝ := 0.7435
def a : ℝ := 16.5
def b : ℝ := 16.218
def τ : ℝ := 4.8561
def θ : ℝ := 0.18
def ζ : ℝ := 0.17
def lam : ℝ := 0.07
def u₀ := m - a/24

def shift (x : ℝ) := x - 1/24
def edgeU (x : ℝ) := m + a * shift x
def edgeE (x : ℝ) := 9.9 * (shift x)^2 / (1+0.56*x)
def edgeL (x : ℝ) := (max 0 (x-1/12))^2
def edgeW (x : ℝ) := 1/96 + 3*x^2/4
def edgeJ (x : ℝ) := -τ*θ*edgeE x + ζ*a*(2*edgeL x + 8*(shift x)^2/23)
def sqCost (x : ℝ) := edgeJ x ^ 2 / (96 * lam * edgeW x)
def edgeG (x : ℝ) := τ*edgeE x + 2*ζ*(23*m-a*shift x)*edgeL x -
    4*ζ*edgeU x*(shift x)^2/23 - sqCost x
def edgeV (x : ℝ) := (1+p*m+(p+1)*b*shift x-p*a*0.9787*(shift x)^2-edgeG x)/(p+1)

theorem lam_pos : 0 < lam := by norm_num [lam]
theorem edgeW_pos (x : ℝ) : 0 < edgeW x := by unfold edgeW; positivity
theorem edgeU_linear (x : ℝ) : edgeU x = u₀ + a*x := by unfold edgeU shift u₀; ring
theorem edgeU_pos {x : ℝ} (h : 0 ≤ x) : 0 < edgeU x := by
  rw [edgeU_linear]
  unfold u₀ m a
  linarith

theorem edgeV_identity (x : ℝ) : (p+1) * edgeV x =
    1+p*m+(p+1)*b*shift x-p*a*0.9787*(shift x)^2-edgeG x := by
  exact mul_div_cancel₀ _ (by norm_num [p] : p+1 ≠ 0)

namespace Diagram
variable (P : Diagram)

def U (i j : Node) := edgeU (P.x i j)
def E (i j : Node) := edgeE (P.x i j)
def L (i j : Node) := edgeL (P.x i j)
def W (i j : Node) := edgeW (P.x i j)
def J (i j : Node) := edgeJ (P.x i j)
def cost (i j : Node) := sqCost (P.x i j)
def G (i j : Node) := edgeG (P.x i j)
def V (i j : Node) := edgeV (P.x i j)

theorem U_pos (i j : Node) : 0 < P.U i j := edgeU_pos (P.nonneg i j)
theorem U_symm (i j : Node) : P.U i j = P.U j i := congrArg _ (P.symm i j)
theorem U_eq (i j : Node) : P.U i j = m + a * P.δ i j := rfl
theorem U_lin (i j : Node) : P.U i j = u₀ + a * P.x i j := edgeU_linear _
theorem L_symm (i j : Node) : P.L i j = P.L j i := congrArg _ (P.symm i j)
theorem W_pos (i j : Node) : 0 < P.W i j := edgeW_pos _
theorem J_eq (i j : Node) : P.J i j =
    -τ*θ*P.E i j + ζ*a*(2*P.L i j + 8*(P.δ i j)^2/23) := rfl
theorem cost_eq (i j : Node) : P.cost i j = P.J i j ^ 2 / (96 * lam * P.W i j) := rfl
theorem G_eq (i j : Node) : P.G i j =
    τ*P.E i j + 2*ζ*(23*m-a*P.δ i j)*P.L i j - 4*ζ*P.U i j*(P.δ i j)^2/23 - P.cost i j := rfl
theorem V_eq (i j : Node) : (p+1)*P.V i j =
    1+p*m+(p+1)*b*P.δ i j-p*a*0.9787*(P.δ i j)^2-P.G i j := edgeV_identity _

theorem row_W (i : Node) : row P.W i ≤ 1 := by
  unfold row W edgeW
  rw [Finset.sum_add_distrib,Finset.sum_const,card_others,nsmul_eq_mul,Nat.cast_ofNat,
    ← Finset.sum_div,← Finset.mul_sum]
  linarith [P.row_sq_off i]

theorem row_U (i : Node) : row P.U i = 24*m + a*P.h i := by
  unfold row
  simp_rw [P.U_eq]
  rw [Finset.sum_add_distrib,Finset.sum_const,card_others,nsmul_eq_mul,Nat.cast_ofNat,
    ← Finset.mul_sum]
  rw [← P.row_δ i]
  rfl

theorem mean_U : ea P.U = m - a*P.D/24 := by
  have hr : row P.U = fun i => 24*m + a*P.h i := funext P.row_U
  rw [ea,hr,av_add,av_const,av_mul,P.av_h]
  ring

theorem mean_H : ea P.H = -2*P.D := by
  unfold H
  rw [ea_add (fun i _ => P.h i) (fun _ j => P.h j),ea_left,ea_right,P.av_h]
  ring

theorem row_U_sq : ea (fun i j => P.U i j * (P.h i)^2) = m*P.H₂ + a*P.H₃/24 := by
  let f := fun i => (P.h i)^2
  have he : (fun i j => P.U i j * (P.h i)^2) = fun i j => f i * P.U i j := by
    funext i j; exact mul_comm _ _
  rw [he,ea_row]
  have hh : (fun i => f i * row P.U i) = fun i => (24*m)*f i + a*(P.h i)^3 := by
    funext i
    rw [P.row_U]
    unfold f
    ring
  rw [hh,av_add,av_mul,av_mul]
  unfold H₂ H₃ f
  ring

end Diagram

end
end Leech24.Angle
