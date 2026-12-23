import Leech24.WorstDirection

/-!
# Cycle radii along a sharp perturbation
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

variable {d e : Space}

variable {A : Space →ₗ[ℝ] Space} {i₁ j₁ : Ax}

theorem Family.first_cycle_moment (h : Family r n) (hx : Level H x 1) (a : Fin r) :
    ⟪momentVec x,cycleMoment H a⟫ = ((n:ℝ)-1)/n^2 := by
  obtain ⟨j,_,hj⟩ := h.first_coord hx a
  rw [cycleMoment_inner]
  simp only [mean,tensor_sq,real_inner_comm (H.y a _),hj,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
  have hn := (len_pos n).ne'
  field_simp
  ring

theorem Family.beta_cycle_moment (h : Family r n) (hg : IsGram H.y)
    (x : Space) (θ : Fin r → ℝ) (a : Fin r) :
    ⟪mat H (beta H x θ),cycleMoment H a⟫ = 6*(θ a / n) := by
  rw [cycleMoment,h.mat_pair hg,flat_vec,inner_zero_right,sub_zero,sum_eq_single a]
  · simp only [flat,atom,if_true,← sum_mul,h.beta_mass]
    ring
  · intro b _ he
    simp [flat,atom,he]
  simp

omit [NeZero r] in
theorem cycle_trace (H : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) :
    ⟪identTensor,cycleMoment H a⟫ = 2 := by
  rw [cycleMoment_inner,mean]
  simp only [real_inner_comm (momentVec _),Frame.moment_trace,H.radius,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ (len_pos n).ne']

theorem Family.first_moment_diff (h : Family r n) (hg : IsGram H.y)
    (hx : Level H x 1) (θ : Fin r → ℝ) (a b : Fin r) :
    ⟪gapTensor H x θ,cycleMoment H a - cycleMoment H b⟫ =
       -6*((θ a - θ b)/n) := by
  rw [gapTensor,removeTrace,inner_sub_left,real_inner_smul_left,inner_sub_right,
    inner_sub_right,cycle_trace,cycle_trace,rawGap,inner_sub_left,inner_sub_left,
    h.first_cycle_moment hx,h.first_cycle_moment hx,h.beta_cycle_moment hg,h.beta_cycle_moment hg]
  ring

theorem Worst.radius_diff (hp : Worst H x θ u P) (h : Family r n)
    (hg : IsGram H.y) (hx : Level H x 1) (d : Space) (a b : Fin r) :
    radius H P d a - radius H P d b = u/firstNorm n θ * (6*((θ a-θ b)/n)) := by
  rw [equation_F11,equation_F11,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,
    ← inner_sub_right,hp.direction,real_inner_smul_left,h.first_moment_diff hg hx]
  ring

theorem Worst.equal_radii (hp : Worst H x (uniform r) u P) (h : Family r n)
    (hg : IsGram H.y) (hx : Level H x 1) (d : Space) (a b : Fin r) :
    radius H P d a = radius H P d b := by
  rw [← sub_eq_zero,hp.radius_diff h hg hx]
  simp [uniform]

theorem Worst.max_radius (hp : Worst H x (atom a) u P) (h : Family r n)
    (hg : IsGram H.y) (hx : Level H x 1) (d : Space) (b : Fin r) :
    radius H P d b ≤ radius H P d a := by
  rw [← sub_nonneg,hp.radius_diff h hg hx]
  have hu : 0 ≤ u := hp.size ▸ (norm_nonneg (traceless P))
  have ht := h.norm_pos (atom_prob a)
  have hr : 0 ≤ atom a a - atom a b := by simp [atom]; split <;> norm_num
  positivity

end
end Leech24.ExteriorBounds
