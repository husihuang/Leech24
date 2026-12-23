import Leech24.BlockTest

/-!
# A vanishing trace forces the deformation of every eigenaxis to vanish
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}

theorem avg_axis (b : OrthonormalBasis Ax ℝ Space) (i : Ax) :
    avg (fun x => ⟪x,b i⟫^2) = 1/24 := by
  have he := axis_step b ∅ i (show 0 ≤ 4 by decide)
  norm_num [oneAxis,momentZ,avg_const] at he
  linarith

theorem avg_quad (b : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) :
    avg (quad b d) = (∑ i, d i) / 24 := by
  unfold quad
  rw [avg_sum Finset.univ (fun i x => d i * ⟪x,b i⟫^2)]
  simp_rw [avg_mul,avg_axis]
  rw [← Finset.sum_mul,mul_one_div]

theorem avg_zero {f : Space → ℝ} (hh : ∀ z ∈ shell4, 0 ≤ f (unitPt z))
    (hz : avg f = 0) {z : Space} (h : z ∈ shell4) : f (unitPt z) = 0 := by
  rw [avg,div_eq_zero_iff] at hz
  exact (Finset.sum_eq_zero_iff_of_nonneg hh).mp (hz.resolve_right (by norm_num)) z h

theorem recover_axis (b : OrthonormalBasis Ax ℝ Space) (hd : ∑ i, d i = 0) (i : Ax) :
    26 * stretch b d {i} 1 = d i/12 := by
  have he := stretch_eq b hd {i} (show 1 ≤ 4 by decide)
  rw [moment_eval b (Finset.singleton_nonempty _) (by decide)] at he
  norm_num [betaM] at he
  linarith

theorem quad_strict (b : OrthonormalBasis Ax ℝ Space)
    (hp : ∀ z ∈ shell4, 0 ≤ quad b d (unitPt z)) :
    (∀ i, d i = 0) ∨ 0 < ∑ i, d i := by
  have hh := avg_nonneg hp
  rw [avg_quad] at hh
  by_cases hd : 0 < ∑ i, d i
  · exact Or.inr hd
  have hz : ∑ i, d i = 0 := by linarith
  have he : avg (quad b d) = 0 := by rw [avg_quad,hz,zero_div]
  left
  intro i
  have h0 : stretch b d {i} 1 = 0 := by
    rw [stretch,avg,Finset.sum_eq_zero,zero_div]
    intro z hz
    rw [avg_zero hp he hz,zero_mul]
  linarith [recover_axis b hz i]

end
end Leech24.Rigidity
