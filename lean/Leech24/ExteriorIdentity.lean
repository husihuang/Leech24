import Leech24.CycleCenters

/-!
# The exact comparison and cancellation of the center term, (F11)–(F12)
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

def gapValue (H : Hole Standard.Λ (Fin r) (Fin n)) (P : Space ≃L[ℝ] Space)
    (d x : Space) (θ : Fin r → ℝ) :=
  distanceSq P d x - ∑ a, θ a * radius H P d a

def cycleMoment (H : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) := mat H (flat n (atom a))

omit [NeZero n] [NeZero r] in
theorem cycleMoment_inner (H : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) (V : Tensor) :
    ⟪V,cycleMoment H a⟫ = mean (fun i => ⟪V,momentVec (H.y a i)⟫) := by
  rw [real_inner_comm (cycleMoment H a),cycleMoment,pair_mat,sum_eq_single a]
  · simp only [mean,flat,atom,if_true,div_mul_eq_mul_div,one_mul,← sum_div]
    exact congrArg (fun z => z/(n:ℝ)) (sum_congr rfl (fun _ _ => real_inner_comm _ _))
  · intro b _ he
    simp [flat,atom,he]
  simp

omit [NeZero r] in
theorem equation_F11 (H : Hole Standard.Λ (Fin r) (Fin n)) (P : Space ≃L[ℝ] Space)
    (d : Space) (a : Fin r) :
    radius H P d a = 2 * lambda P + ⟪traceless P,cycleMoment H a⟫ + q d := by
  simp only [cycleMoment_inner,eval_traceless,H.radius,mean,radius,siteSq,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ (len_pos n).ne']
  ring

omit [NeZero r] [NeZero n] in
theorem Equalizes.at_site (hd : Equalizes H P d) (a : Fin r) (i : Fin n) :
    ⟪momentVec (H.y a i),traceless P⟫ =
    radius H P d a - (q d + 2*lambda P) + 2*⟪H.y a i,pull P d⟫ := by
  rw [real_inner_comm (traceless P),eval_traceless,H.radius,pull_eq,
    ← hd a i,distanceSq,q_sub]
  ring

theorem Family.interpolate (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hd : Equalizes H P d) (x : Space) :
    ⟪mat H (beta H x θ),traceless P⟫ =
      (∑ a, θ a * radius H P d a) - (q d + 2*lambda P) + 2*⟪P x,d⟫ := by
  have he := pair_vec H (beta H x θ) (pull P d)
  rw [h.beta_vec hg,pull_eq] at he
  rw [pair_mat,he]
  have hs (a i) :
      beta H x θ a i * ⟪momentVec (H.y a i),traceless P⟫ =
        beta H x θ a i * (radius H P d a - (q d + 2*lambda P)) +
          2*(beta H x θ a i * ⟪H.y a i,pull P d⟫) := by rw [hd.at_site]; ring
  simp only [hs,sum_add_distrib,← sum_mul,h.beta_mass,← mul_sum]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,ht.mass,one_mul]

theorem Family.equation_F12 (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hd : Equalizes H P d) (x : Space) :
    gapValue H P d x θ = (q x - 2)*lambda P + ⟪traceless P,gapTensor H x θ⟫ := by
  rw [gapTensor,remove_pair (traceless_orth _),rawGap,inner_sub_right,eval_traceless,
    real_inner_comm (mat _ _),h.interpolate hg ht hd,gapValue,distanceSq,q_sub]
  ring

end
end Leech24.ExteriorBounds
