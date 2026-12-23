import Leech24.ThetaZero
import Leech24.DiagramHeight

/-!
# The first coefficient is the trace-free quadratic moment of the roots
-/
namespace Leech24.HarmonicTheta
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Gaussian Coordinates Cover
open Real (pi)
open Complex (I)
variable {L : Submodule ℤ Space} {w : ℂ} {d : Ax → ℝ}
  {B : OrthonormalBasis Ax ℝ Space} {t : ℝ} {x : Space}
variable [DiscreteTopology L]

def firstFibre (h : Unimodular L) : fibre h 1 ≃ ↥(roots L) where
  toFun v := ⟨v.val.val,Cover.root_mem.mpr ⟨v.val.property,by
    simpa using (level_iff h v.val 1).mp v.property⟩⟩
  invFun v := ⟨⟨v.val,(Cover.root_mem.mp v.property).1⟩,(level_iff h _ 1).mpr
    (by simpa using (Cover.root_mem.mp v.property).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem zero_moment (h : Unimodular L) (B : OrthonormalBasis Ax ℝ Space)
    (hd : ∑ i, d i = 0) : ∑ y ∈ roots L, diagQ (ofONB B) d y = 0 := by
  have he : (∑ y ∈ roots L, term B d (1/2) y) = 0 := by
    rw [← Finset.tsum_subtype,← (firstFibre h).tsum_eq]
    exact vanishing h B hd 1
  have hf : (∑ y ∈ roots L, term B d (1/2) y) =
      ↑(∑ y ∈ roots L, diagQ (ofONB B) d y) * Complex.exp (-((pi:ℂ)*(1/2))*2) := by
    rw [Complex.ofReal_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [term,(Cover.root_mem.mp hy).2]; norm_num
  rw [hf] at he
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (Complex.exp_ne_zero _))

end
end Leech24.HarmonicTheta
