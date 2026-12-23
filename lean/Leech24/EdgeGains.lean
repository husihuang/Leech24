import Leech24.EdgeRays

/-!
# Interchanging the two neighbor sums and checking R₂ and R₃
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


theorem transpose_rows (f g : Edges) :
    ea (fun i j => f i j * row g i) = ea (fun i j => row f i * g i j) := by
  have he : (fun i j => f i j * row g i) = fun i j => row g i * f i j := by
    funext i j; exact mul_comm _ _
  rw [he,ea_row,ea_row]
  exact congrArg (· / 24) (av_congr fun _ => mul_comm _ _)

namespace Diagram
variable (P : Diagram)

def gain (i j : Node) := 2 * ((23*m - a*P.δ i j)*P.L i j + a*P.h i*P.L i j)

theorem weighted_rows : ea (fun i j => P.U i j * P.twoRows i j) = ea P.gain := by
  have he : ea (fun i j => P.U i j * P.twoRows i j) =
      ea (fun i j => P.U i j * (row P.L i + row P.L j) - 2 * (P.U i j * P.L i j)) := by
    refine ea_congr fun i j h => ?_
    rw [P.twoRows_eq h]; ring
  rw [he,ea_sub,ea_mul,ea_symm_ends P.U P.U_symm (row P.L),transpose_rows,
    ← ea_mul,← ea_mul,← ea_sub]
  refine ea_congr fun i j _ => ?_
  rw [P.row_U,P.U_eq,gain]
  ring

theorem energy_mean : ea (fun i j => P.U i j * P.energy i j) =
    ea (fun i j => P.U i j * P.M i j) + ea P.gain - ea P.centerLoss / 23 := by
  rw [← P.weighted_rows,← ea_add,← ea_div,← ea_sub]
  refine ea_congr fun i j h => ?_
  rw [P.energy_eq h]
  unfold center centerLoss
  ring

def restH (i j : Node) := ∑ k ∈ rest i j, P.h k ^ 2
def R₂ := a/192*P.D*P.H₂ + 1/100 * ea (fun i j => P.U i j * P.h i ^ 2)

theorem R₂_nonneg : 0 ≤ P.R₂ := by
  have h₁ := P.D_nonneg
  have h₂ := P.H₂_nonneg
  have h₃ := ea_nonneg (f := fun i j => P.U i j * P.h i^2)
    (fun i j _ => mul_nonneg (P.U_pos i j).le (sq_nonneg _))
  unfold R₂ a
  positivity

theorem loss_mean : 0.005 * ea (fun i j => P.U i j * P.restH i j) =
    m*P.H₂/8 - P.R₂ := by
  have he : ea (fun i j => P.U i j * P.restH i j) =
      ea (fun i j => (25*P.H₂)*P.U i j - P.U i j * (P.h i^2 + P.h j^2)) := by
    refine ea_congr fun i j hij => ?_
    rw [restH,rest_sum_all hij (fun k => P.h k^2)]
    unfold H₂
    ring
  rw [he,ea_sub,ea_mul,P.mean_U,ea_symm_ends P.U P.U_symm (fun i => P.h i ^ 2),R₂]
  ring

def penalty (i j : Node) :=
  (48*lam*P.W i j*P.h i + P.J i j)^2 / (96*lam*P.W i j)

def R₃ := ea P.penalty + lam*(P.H₂ - 24*ea (fun i j => P.W i j * P.h i ^ 2))

theorem penalty_eq (i j : Node) : P.penalty i j =
    (24*lam)*(P.W i j * P.h i^2) + P.h i*P.J i j + P.cost i j := by
  rw [penalty,P.cost_eq]
  have hl := lam_pos
  have hw := P.W_pos i j
  field_simp
  ring

theorem W_budget : 24*ea (fun i j => P.W i j * P.h i ^ 2) ≤ P.H₂ := by
  have he : (fun i j => P.W i j * P.h i ^ 2) = fun i j => P.h i^2 * P.W i j := by
    funext i j; exact mul_comm _ _
  rw [he,ea_row P.W (fun i => P.h i^2),mul_div_cancel₀ _ (by norm_num : (24:ℝ) ≠ 0)]
  exact av_mono fun i => mul_le_of_le_one_right (sq_nonneg _) (P.row_W i)

theorem R₃_nonneg : 0 ≤ P.R₃ :=
  add_nonneg (ea_nonneg (fun i j _ => div_nonneg (sq_nonneg _)
    (mul_pos (mul_pos (by norm_num) lam_pos) (P.W_pos i j)).le))
    (mul_nonneg lam_pos.le (sub_nonneg.mpr P.W_budget))

theorem J_mean : ea (fun i j => P.h i * P.J i j) = -lam*P.H₂ - ea P.cost + P.R₃ := by
  have he : P.penalty = fun i j =>
      (24*lam)*(P.W i j * P.h i^2) + P.h i*P.J i j + P.cost i j :=
    funext (fun i => funext (P.penalty_eq i))
  rw [R₃,he,ea_add,ea_add,ea_mul (24*lam)]
  ring

end Diagram

end
end Leech24.Angle
