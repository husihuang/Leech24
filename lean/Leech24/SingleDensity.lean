import Leech24.BoostDet
import Leech24.TraceCuts
import Leech24.IntrusionPacking

/-!
# The volume threshold for one-axis examples
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

theorem density_iff (P : Space ≃L[ℝ] Space) :
    0.85 < Extraction.rho (Stability.deform P) ↔ detSmall P := by
  refine ⟨small_det (Stability.deform_carries P),fun hd => ?_⟩
  have he := covolume_image Standard.Λ P
  rw [standard_volume,mul_one] at he
  have hp := ZLattice.covolume_pos (Stability.deform P) MeasureTheory.volume
  rw [Extraction.rho,← one_div,lt_div_iff₀ hp]
  rw [detSmall,← sq_abs,← he] at hd
  unfold Stability.deform at hp ⊢
  nlinarith only [hd,hp]

theorem OneAxis.below7 (h : OneAxis P x (param 7 2)) :
    Extraction.rho (Stability.deform P) ≤ 0.85 := by
  rw [← not_lt,density_iff,detSmall,h.det]
  norm_num [param,delta,axial]

theorem OneAxis.below9 (h : OneAxis P x (param 9 2)) :
    Extraction.rho (Stability.deform P) ≤ 0.85 := by
  rw [← not_lt,density_iff,detSmall,h.det]
  norm_num [param,delta,axial]

theorem OneAxis.above25 (h : OneAxis P x (param 25 2)) :
    0.85 < Extraction.rho (Stability.deform P) := by
  rw [density_iff,detSmall,h.det]
  norm_num [param,delta,axial]

end
end Leech24.Intrusion
