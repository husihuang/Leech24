import Leech24.TwoEndpoint

/-!
# A directional lower bound for the squared Hilbert–Schmidt distance
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame

variable {ι : Type*} [Fintype ι] {p : Space} {r s : ℝ}

def defect (f : ι → Space) (c : ι → ℝ) :=
  (∑ i, ∑ j, c i * c j * ⟪f i,f j⟫ ^ 2) - 2 * ∑ i, c i * q (f i) + 24

def ray (f : ι → Space) (c : ι → ℝ) (p : Space) :=
  ∑ i, c i * ⟪p,f i⟫ ^ 2

theorem defect_eq (f : ι → Space) (c : ι → ℝ) (b : OrthonormalBasis Ax ℝ Space) :
    defect f c = ∑ i, q (b i - moment f c (b i)) := by
  rw [defect,← moment_square f c b,← moment_trace f c b]
  simp_rw [q_sub]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  have he : ∑ i, q (b i) = 24 := by simp [q,b.norm_eq_one,Ax]
  rw [he]; ring

theorem ray_eq (f : ι → Space) (c : ι → ℝ) (p : Space) :
    ray f c p = ⟪p,moment f c p⟫ := by
  rw [moment,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right,real_inner_comm (f i) p]
  ring

theorem ray_unit (f : ι → Space) (c : ι → ℝ) (hp : ‖p‖ = 1) (r : ℝ) :
    2*r*(ray f c p - 1) - r^2 ≤ defect f c := by
  let a := EuclideanSpace.basisFun Ax ℝ
  let b := a.map (Submodule.span ℝ {a 0 - p})ᗮ.reflection
  have he : b 0 = p := by
    unfold b
    rw [OrthonormalBasis.map_apply]
    exact Submodule.reflection_sub (by rw [hp,a.norm_eq_one])
  rw [defect_eq f c b]
  apply le_trans _ (Finset.single_le_sum
    (f := fun i => q (b i - moment f c (b i))) (fun i _ => q_nonneg _) (Finset.mem_univ 0))
  dsimp only
  rw [he,ray_eq]
  have ha := inner_sq_le p (p-moment f c p)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,hp,one_pow,show q p = 1 by simp [q,hp]] at ha
  linarith only [ha,sq_nonneg (r - (⟪p,moment f c p⟫-1))]

theorem ray_bound (f : ι → Space) (c : ι → ℝ) (hn : p ≠ 0) (hp : q p ≤ s)
    (hc : ∀ i, 0 ≤ c i) (hr : 0 ≤ r) :
    2*r*(ray f c p / s - 1) - r^2 ≤ defect f c := by
  have hu : ‖‖p‖⁻¹ • p‖ = 1 := by simp [norm_smul,norm_ne_zero_iff.mpr hn]
  have hh := ray_unit f c hu r
  have he : ray f c (‖p‖⁻¹ • p) = ray f c p / q p := by
    simp only [ray,real_inner_smul_left,mul_pow,inv_pow,div_eq_inv_mul,q,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he] at hh
  apply le_trans _ hh
  have hz : 0 ≤ ray f c p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  gcongr
  exact q_pos hn

end
end Leech24.Extraction
