import Leech24.TangentMean

/-!
# Identity (H5), with all remainders defined by finite sums

No numerical integration or symbolic orbit certificate is used in
the identity. The proof expands the geometric expressions themselves.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


def Cd := 0.48*τ - θ + (p*(a+0.96*m)-(p+1)*b)/24
def Ch := 0.1000*τ - lam - p*a*0.0781/12 - m/8 - (ζ/23)*(5*m/3 + 2*a*4.9/24)
def C2 := p*a*0.0753/24 - τ*(0.1401-0.4538*θ) - 25*u₀*ζ/276

theorem Cd_exact : Cd = 1.952313 := by norm_num [Cd,p,a,b,m,τ,θ]
theorem Ch_exact : Ch = -53612543/55200000 := by norm_num [Ch,p,a,m,τ,ζ,lam]
theorem Cd_Ch : Cd + 2*Ch = 1356479/138000000 := by rw [Cd_exact,Ch_exact]; norm_num
theorem C2_gt : 0.31 < C2 := by norm_num [C2,p,a,τ,θ,u₀,m,ζ]

namespace Diagram
variable (P : Diagram)

def vertex₁ := 0.4538*P.D + ea P.E

def vertex₂ := 0.48*P.D + 0.1000*P.H₂ - 0.1401*P.D^2 +
    ea (fun i j => (1-θ*(P.h i+P.D))*P.E i j)

def combined (k c j : ℝ) :=
  ea (P.edgeLower k c j) + τ*P.vertex₂ + θ*P.D*(τ*P.vertex₁ - 1)

theorem vertex_part : τ*P.vertex₂ + θ*P.D*(τ*P.vertex₁ - 1) =
    (0.48*τ-θ)*P.D + 0.1000*τ*P.H₂ - τ*(0.1401-0.4538*θ)*P.D^2
    + τ*ea P.E - τ*θ*ea (fun i j => P.h i * P.E i j) := by
  have h : (fun i j => (1-θ*(P.h i+P.D))*P.E i j) =
      fun i j => (1-θ*P.D)*P.E i j - θ*(P.h i*P.E i j) := by funext i j; ring
  rw [vertex₂,vertex₁,h,ea_sub,ea_mul,ea_mul]
  ring

set_option maxHeartbeats 500000 in
theorem identity_H5 (k c j : ℝ) (he : k - 48*c + 24*j = -24/25) :
    P.combined k c j = 1 + Cd*P.D + Ch*P.H₂ + C2*P.D^2 +
      p*a*((k-0.9787)*P.Z + (0.0781-c)/12*P.H₂ + (j-0.0753)/24*P.D^2)
      + ζ*ea (fun i l => P.U i l * P.M i l) + (ζ/23)*P.R₁ + P.R₂ + P.R₃ := by
  rw [combined, add_assoc, P.vertex_part, P.edgeLower_mean, P.tangent_mean k c j he,
    P.G_mean,P.energy_mean,P.centerLoss_mean]
  unfold Cd Ch C2
  ring

theorem combined_lower {k c j : ℝ} (he : k - 48*c + 24*j = -24/25)
    (hk : 0.011913 ≤ p*a*(k-0.9787)) (hc : c ≤ 0.0781) (hj : 0.0753 ≤ j) :
    1 + 0.00982*P.D + 0.31*P.D^2 + 0.011913*P.Z ≤ P.combined k c j := by
  rw [P.identity_H5 _ _ _ he]
  have h₁ := mul_le_mul_of_nonpos_left P.H₂_le
    (show Ch ≤ 0 by rw [Ch_exact]; norm_num)
  have h₂ := mul_le_mul_of_nonneg_right
    (show 0.00982 ≤ Cd + 2*Ch by rw [Cd_Ch]; norm_num) P.D_nonneg
  have h₃ := mul_le_mul_of_nonneg_right C2_gt.le (sq_nonneg P.D)
  have h₄ := mul_le_mul_of_nonneg_right hk P.Z_nonneg
  have h₅ : 0 ≤ p*a*((0.0781-c)/12*P.H₂+(j-0.0753)/24*P.D^2) := by
    have hh := sub_nonneg.mpr hc
    have hj' := sub_nonneg.mpr hj
    have hp := P.H₂_nonneg
    unfold p a
    positivity
  have h₆ := mul_nonneg (by norm_num [ζ] : 0 ≤ ζ) P.M_mean
  have h₇ := mul_nonneg (by norm_num [ζ] : 0 ≤ ζ/23) P.R₁_nonneg
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,P.R₂_nonneg,P.R₃_nonneg]

theorem angle_bound {A B k c j : ℝ} (he : k - 48*c + 24*j = -24/25)
    (hk : 0.011913 ≤ p*a*(k-0.9787)) (hc : c ≤ 0.0781) (hj : 0.0753 ≤ j)
    (ha₁ : P.vertex₁ ≤ A) (ha₂ : P.vertex₂ ≤ A)
    (hb : ea (P.edgeLower k c j) ≤ B) (hb₀ : 0 ≤ B) :
    1 + 0.00982*P.D + 0.01*P.Z ≤ τ*A+B := by
  have hτ : 0 < τ := by norm_num [τ]
  have ht := mul_nonneg (show 0 ≤ θ by norm_num [θ]) P.D_nonneg
  have hu := mul_le_mul_of_nonneg_left ha₂ hτ.le
  have hv := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ha₁ hτ.le).trans (le_add_of_nonneg_right hb₀)) ht
  have h₁ := P.combined_lower he hk hc hj
  unfold combined at h₁
  have hh : 1 + 0.00982*P.D + 0.31*P.D^2 + 0.011913*P.Z ≤ τ*A+B + θ*P.D*(τ*A+B-1) := by
    linarith only [h₁,hu,hv,hb]
  apply le_of_mul_le_mul_left _ (show 0 < 1+θ*P.D by linarith)
  have hz := mul_le_mul_of_nonneg_right P.D_le P.Z_nonneg
  unfold θ at hh ⊢
  linarith only [hh,hz,P.Z_nonneg,sq_nonneg P.D]

end Diagram

end
end Leech24.Angle
