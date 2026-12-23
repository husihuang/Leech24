import Leech24.AffineWeights
import Leech24.TraceRemoval

/-!
# The trace-free tensor controlling the exterior comparisons in (F12)
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


variable {m : Fin r → Fin n → ℕ}

variable {V W : Tensor} {s t u : ℝ}

def rawGap (H : Hole Standard.Λ (Fin r) (Fin n)) (x : Space) (θ : Fin r → ℝ) :=
  momentVec x - mat H (beta H x θ)

def gapTensor (H : Hole Standard.Λ (Fin r) (Fin n)) (x : Space) (θ : Fin r → ℝ) :=
  removeTrace (rawGap H x θ)

theorem Family.raw_trace (h : Family r n) (ht : Probability θ)
    (H : Hole Standard.Λ (Fin r) (Fin n)) (x : Space) :
    ⟪rawGap H x θ,identTensor⟫ = q x - 2 := by
  simp only [rawGap,inner_sub_left,Frame.moment_trace,mat_trace,h.beta_mass,ht.mass,mul_one]

theorem Family.mat_norm (h : Family r n) (hg : IsGram H.y) (x : Space) (θ : Fin r → ℝ) :
    q (mat H (beta H x θ)) = 6*(sqMass θ / n + energy (coord H x)) - q x := by
  rw [q,← real_inner_self_eq_norm_sq,h.mat_pair hg,h.beta_vec hg,
    real_inner_self_eq_norm_sq,← h.beta_energy,energy,q]
  simp only [sq]

theorem Family.gap_sq (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (x : Space) :
    q (gapTensor H x θ) = q x^2 + 6*(sqMass θ/n + energy (coord H x)) - q x -
      2*(∑ a, ∑ i, beta H x θ a i * ⟪H.y a i,x⟫^2) - (q x-2)^2/24 := by
  rw [gapTensor,remove_sq,h.raw_trace ht,rawGap,q_sub,point_sq,h.mat_norm hg,
    real_inner_comm (mat H _),pair_mat]
  simp only [tensor_sq]
  ring

theorem Family.gap_le (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (x : Space) :
    ‖gapTensor H x θ‖ ≤ q x + sqrt ((6*rowBound n-1)*q x + 6/n) := by
  apply le_trans (remove_le (rawGap H x θ))
  apply le_trans (norm_sub_le _ _)
  rw [point_norm]
  apply add_le_add le_rfl
  apply Real.le_sqrt_of_sq_le
  change q (mat H (beta H x θ)) ≤ _
  rw [h.mat_norm hg]
  have hh := mul_le_mul_of_nonneg_right ht.upper (inv_nonneg.mpr (len_pos n).le)
  simp only [div_eq_mul_inv]
  linarith only [hh,h.coord_bound hg x]

end
end Leech24.ExteriorBounds
