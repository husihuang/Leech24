import Leech24.EdgeGains

/-!
# Exact cancellation of the three midpoint coefficients

The relation k − 48c + 24j = −24/25 is used as an equality before
any one-sided numerical estimates.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
variable (P : Diagram)

def midRatio (k c j : ℝ) (i l : Node) := 1-k*P.δ i l + c*P.H i l + j*P.D
def tangent (k c j : ℝ) (i l : Node) :=
  (p+1)*P.V i l - p*P.U i l * P.midRatio k c j i l
def edgeLower (k c j : ℝ) (i l : Node) :=
  P.tangent k c j i l + P.U i l*(ζ*P.energy i l - 0.005*P.restH i l)

theorem tangent_eq (k c j : ℝ) (i l : Node) :
    P.tangent k c j i l =
      (1-p*m*j*P.D)
      + ((p+1)*b-p*a+p*m*k-p*a*j*P.D)*P.δ i l
      + (p*a*(k-0.9787))*(P.δ i l ^ 2)
      - (p*m*c)*P.H i l - (p*a*c)*(P.δ i l * P.H i l) - P.G i l := by
  rw [tangent,P.V_eq,P.U_eq,midRatio]
  ring

theorem tangent_mean (k c j : ℝ) (he : k - 48*c + 24*j = -24/25) :
    ea (P.tangent k c j) = 1 + ((p*(a+0.96*m)-(p+1)*b)/24)*P.D
      + p*a*(k-0.9787)*P.Z - p*a*c*P.H₂/12 + p*a*j*P.D^2/24 - ea P.G := by
  have h := funext (fun i => funext (P.tangent_eq k c j i))
  rw [h]
  simp only [ea_sub,ea_add,ea_const,ea_mul,P.ea_δ,P.mean_H,P.δ_H]
  unfold Z
  rw [show k = -24/25 + 48*c - 24*j by linarith]
  ring

theorem edgeLower_mean (k c j : ℝ) :
    ea (P.edgeLower k c j) =
    ea (P.tangent k c j) + ζ*ea (fun i l => P.U i l * P.energy i l) -
      (m*P.H₂/8 - P.R₂) := by
  rw [← P.loss_mean,← ea_mul,← ea_mul,← ea_add,← ea_sub]
  refine ea_congr fun i l _ => ?_
  unfold edgeLower
  ring

theorem local_identity (i j : Node) :
    P.G i j = τ*P.E i j + ζ*P.gain i j - (ζ/23)*P.localLoss i j -
      P.h i*P.J i j - (τ*θ)*(P.h i * P.E i j) - P.cost i j := by
  rw [P.G_eq,P.J_eq,gain,localLoss]
  ring

theorem G_mean :
    ea P.G = τ*ea P.E + ζ*ea P.gain - (ζ/23)*ea P.localLoss -
      (-lam*P.H₂-ea P.cost+P.R₃) - (τ*θ)*ea (fun i j => P.h i*P.E i j) - ea P.cost := by
  rw [← P.J_mean,← ea_mul,← ea_mul,← ea_mul,← ea_mul,← ea_add,← ea_sub,
    ← ea_sub,← ea_sub,← ea_sub]
  exact ea_congr fun i j _ => P.local_identity i j

end Diagram

end
end Leech24.Angle
