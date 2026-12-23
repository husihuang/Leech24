import Leech24.TraceRank

/-!
# The spectral bounds in Appendix A.1 from the actual vertices

The proof works in every dimension. Entrywise comparison with the
Gram matrix, tested on nonnegative vectors, replaces the choice of
a Perron eigenvector. Polarization then gives the full operator bound.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def edgeMatrix (w : ι → V) (i j : ι) := if i = j then (0 : ℝ) else q (w i - w j) / 2 - 1

omit [InnerProductSpace ℝ V] [Fintype ι] in
theorem edge_symm (w : ι → V) (i j : ι) : edgeMatrix w i j = edgeMatrix w j i := by
  rw [edgeMatrix,edgeMatrix,q_sub_comm]
  by_cases h : i = j
  · subst j; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]

omit [InnerProductSpace ℝ V] [Fintype ι] in
theorem edge_nonneg {w : ι → V} (hm : ∀ i j, i ≠ j → 2 ≤ q (w i-w j)) (i j : ι) :
    0 ≤ edgeMatrix w i j := by
  rw [edgeMatrix]
  split
  · exact le_rfl
  · linarith [hm i j (by assumption)]

omit [Fintype ι] in
theorem gram_majorant {w : ι → V} (hr : ∀ i, q (w i) ≤ 1) (i j : ι) :
    edgeMatrix w i j ≤ (if i = j then (1 : ℝ) else 0) - ⟪w i,w j⟫ := by
  unfold edgeMatrix
  split
  · subst j
    rw [real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (hr i)
  · rw [q_sub]
    linarith [hr i,hr j]

variable {X : ι → ι → ℝ}

def form (X : ι → ι → ℝ) (u v : ι → ℝ) :=
  ∑ i, ∑ j, u i * v j * X i j

def sqSum (u : ι → ℝ) := ∑ i, u i ^ 2

def applyMat (X : ι → ι → ℝ) (u : ι → ℝ) (i : ι) := ∑ j, X i j * u j

theorem positive_form {w : ι → V} (hr : ∀ i, q (w i) ≤ 1) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    form (edgeMatrix w) u u ≤ sqSum u := by
  calc
    _ ≤ ∑ i, ∑ j, u i * u j * ((if i = j then (1 : ℝ) else 0) - ⟪w i,w j⟫) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (gram_majorant hr i j) (mul_nonneg (hu i) (hu j))
    _ = sqSum u - q (∑ i, u i • w i) := by
      simp [mul_sub, Finset.sum_sub_distrib, q_sum, mul_ite, sqSum, sq]
    _ ≤ _ := sub_le_self _ (q_nonneg _)

omit [DecidableEq ι] in
theorem abs_form (h : ∀ i j, 0 ≤ X i j) (u : ι → ℝ) :
    |form X u u| ≤ form X (fun i => |u i|) (fun i => |u i|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [abs_mul,abs_mul,abs_of_nonneg (h i j)])

theorem contraction {w : ι → V} (hr : ∀ i, q (w i) ≤ 1)
    (hm : ∀ i j, i ≠ j → 2 ≤ q (w i-w j)) (u : ι → ℝ) :
    |form (edgeMatrix w) u u| ≤ sqSum u := by
  refine (abs_form (edge_nonneg hm) u).trans ?_
  simpa only [sqSum,sq_abs] using positive_form hr (fun i => abs_nonneg (u i))

omit [DecidableEq ι] in
theorem form_swap (hs : ∀ i j, X i j = X j i) (u v : ι → ℝ) :
    form X u v = form X v u := by
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs j i, mul_comm (u j)]

omit [DecidableEq ι] in
theorem polarize (hs : ∀ i j, X i j = X j i) (u v : ι → ℝ) :
    form X (u+v) (u+v) - form X (u-v) (u-v) = 4 * form X u v := by
  rw [show 4 * form X u v = 2 * form X u v + 2 * form X v u by rw [form_swap hs u v]; ring]
  unfold form
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

omit [DecidableEq ι] in
theorem mixed_bound (hs : ∀ i j, X i j = X j i) (hc : ∀ u, |form X u u| ≤ sqSum u)
    (u v : ι → ℝ) : 2 * form X u v ≤ sqSum u + sqSum v := by
  have he : sqSum (u+v) + sqSum (u-v) = 2 * (sqSum u + sqSum v) := by
    unfold sqSum
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  linarith [(abs_le.mp (hc (u+v))).2,(abs_le.mp (hc (u-v))).1,polarize hs u v]

omit [DecidableEq ι] in
theorem apply_sq (hs : ∀ i j, X i j = X j i) (hc : ∀ u, |form X u u| ≤ sqSum u)
    (u : ι → ℝ) : sqSum (applyMat X u) ≤ sqSum u := by
  have he : form X (applyMat X u) u = sqSum (applyMat X u) := by
    unfold form sqSum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
    conv_rhs => rhs; unfold applyMat
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith [mixed_bound hs hc (applyMat X u) u]

end
end Leech24.Angle
