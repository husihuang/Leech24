import Leech24.SimplexCenter

/-!
# Diagonalizing and normalizing an arbitrary traceless perturbation
-/
namespace Leech24.Simplex
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Symmetry Finset
open Real (sqrt)
variable {x v e w : Space} {i j : Ax} {g : Aut}
  {b : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}
  {P : Space ≃L[ℝ] Space} {t B : ℝ}

open Extraction Rigidity ExteriorBounds Stability
variable {H : Hole Standard.Λ (Fin 1) (Fin 25)} {R : ℝ}

variable {f : Aut → ℝ} {r : Ax → ℝ} {a s : ℝ}

theorem moment_norm (hg : IsGram H.y) :
    q (removeTrace (cycleMoment H 0)) = 11/150 := by
  rw [cycleMoment,remove_sq,q,← real_inner_self_eq_norm_sq,shape25.mat_pair hg,
    flat_vec,inner_zero_left,mat_trace]
  have ht (i : Fin 1) : i = 0 := Subsingleton.elim _ _
  norm_num [flat,atom,ht,sum_const,nsmul_eq_mul]

theorem orientation_bound (g : Aut) (P : Space ≃L[ℝ] Space) :
    |orientation P g| ≤ anisotropy P * 0.271 := by
  let D := cycleMoment (transport hole25.hole g) 0
  have hd : ‖removeTrace D‖ ≤ 0.271 := by
    apply le_of_sq_le_sq _ (by norm_num)
    change q (removeTrace D) ≤ _
    rw [show q (removeTrace D) = 11/150 from
      moment_norm (H := transport hole25.hole g) (transport_gram hole25.metric g)]
    norm_num
  rw [orientation,← remove_pair (traceless_orth P)]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))

theorem variance (hr : Diagonalizes P.toLinearMap b r) :
    (∑ i, (r i - lambda P)^2) = anisotropy P ^ 2 := by
  have he (i) : (r i - lambda P)^2 =
      (r i - 1)^2 - (r i - 1) * (traceH P.toLinearMap / 12) +
        (traceH P.toLinearMap / 24)^2 := by unfold lambda; ring
  simp only [he]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,hr.frob,hr.trace,
    sum_const,card_univ,nsmul_eq_mul,show Fintype.card Ax = 24 from Fintype.card_fin _,
    anisotropy_sq,distortion_sq]
  push_cast; ring

theorem normalize (hs : 0 < anisotropy P) :
    ∃ (b : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ), (∑ i, d i) = 0 ∧
      specPow d 2 = 1 ∧ ∀ x, q (P x) - lambda P * q x = anisotropy P * quad b d x := by
  obtain ⟨b,r,hr⟩ := gram_decomp P.toLinearMap
  let d := fun i => (r i - lambda P) / anisotropy P
  refine ⟨b,d,?_,?_,fun x => ?_⟩
  · have he (i) : r i - lambda P = (r i - 1) - traceH P.toLinearMap / 24 := by
      unfold lambda; ring
    simp only [d,he]
    rw [← sum_div,sum_sub_distrib,hr.trace,sum_const,card_univ,nsmul_eq_mul,
      show Fintype.card Ax = 24 from Fintype.card_fin _]
    push_cast; ring
  · simp only [specPow,d,div_pow,← sum_div,variance hr,div_self (pow_pos hs 2).ne']
  rw [show P x = P.toLinearMap x from rfl,at_diag hr,← quad_one b x]
  unfold quad
  rw [Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by
    unfold d
    rw [← mul_assoc (anisotropy P),mul_div_cancel₀ _ hs.ne']
    ring

end
end Leech24.Simplex
