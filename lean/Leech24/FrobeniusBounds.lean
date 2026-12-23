import Leech24.NoQuarters

/-!
# Spectral bounds following from the entrywise square sum
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V}

theorem frob_dev (hb : frobSq F ≤ (3/4)^2) (x : Space) : |dev F x| ≤ 3/4 * q x := by
  have ht : q (momentVec x) = q x ^ 2 := by
    rw [q,← real_inner_self_eq_norm_sq,tensor_sq,real_inner_self_eq_norm_sq]; rfl
  have h := real_inner_mul_inner_self_le (err F) (momentVec x)
  rw [moment_error,← sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  change _ ≤ frobSq F * q (momentVec x) at h
  rw [ht] at h
  have ha := h.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  exact le_of_sq_le_sq (by rw [sq_abs,mul_pow]; exact ha) (by have := q_nonneg x; positivity)

theorem frob_upper (hb : frobSq F ≤ (3/4)^2) (x : Space) :
    q (F x) ≤ 7/4 * q x := by
  have h := (abs_le.mp (frob_dev hb x)).2
  unfold dev at h
  linarith

theorem frob_lower (hb : frobSq F ≤ (3/4)^2) (x : Space) :
    1/4 * q x ≤ q (F x) := by
  have h := (abs_le.mp (frob_dev hb x)).1
  unfold dev at h
  linarith

theorem ordinary_min (hF : LargeImage N F) (hb : frobSq F ≤ (3/4)^2) :
    MinSq (N : Set Space) (8/7) := by
  intro x hx hn
  linarith [hF _ hx hn,frob_upper hb x]

theorem sign_basis (d : Word) (i : Ax) :
    signIso d (basisVec i) = if d i = 0 then basisVec i else -basisVec i := by
  ext j
  change flip d (basisVec i) j = _
  rw [flip_at]
  by_cases he : j = i
  · subst j
    split <;> rfl
  · split <;> split <;> simp [basis_at,he]

theorem sign_q (d : Word) (x : Space) : q (signIso d x) = q x := flip_q d x

def orient (F : Space →ₗ[ℝ] V) (d : Word) := F.comp (signIso d).toLinearEquiv.toLinearMap

theorem orient_apply (F : Space →ₗ[ℝ] V) (d : Word) (x : Space) :
    orient F d x = F (signIso d x) := rfl

theorem orient_budget (F : Space →ₗ[ℝ] V) (d : Word) : budget (orient F d) = budget F := by
  unfold budget devDiag
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [orient_apply,sign_basis]
  split <;> simp

theorem orient_frob (F : Space →ₗ[ℝ] V) (d : Word) : frobSq (orient F d) = frobSq F := by
  rw [frobSq,frobSq,q,q,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    tensor_inner,tensor_inner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he (G : Space →ₗ[ℝ] V) :
      err G (i,j) = ⟪G (basisVec i),G (basisVec j)⟫-⟪basisVec i,basisVec j⟫ := rfl
  rw [he,he,orient_apply,orient_apply]
  conv_lhs =>
    rw [← (signIso d).inner_map_map (basisVec i) (basisVec j),sign_basis,sign_basis]
  split <;> split <;> simp [map_neg,inner_neg_left,inner_neg_right] <;> ring

end
end Leech24.Frame
