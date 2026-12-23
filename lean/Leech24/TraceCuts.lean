import Leech24.LogEndpoints
import Leech24.VolumeChange
import Leech24.ModelVolume
import Leech24.FrameIndex

/-!
# Determinant thresholds for the two spectral envelopes
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {K : ℝ}

def detSmall (T : Space ≃L[ℝ] Space) := LinearMap.det T.toLinearMap ^ 2 < 400/289

theorem small_det [DiscreteTopology L] [IsZLattice ℝ L]
    (ht : ∀ x, x ∈ Standard.Λ ↔ T x ∈ L) (hr : 0.85 < Extraction.rho L) : detSmall T := by
  have he : L = ZLattice.comap ℝ Standard.Λ T.symm.toLinearMap := by
    ext x
    change x ∈ L ↔ T.symm x ∈ Standard.Λ
    rw [ht,T.apply_symm_apply]
  have hq := covolume_image Standard.Λ T
  rw [← he,standard_volume,mul_one] at hq
  have hp := ZLattice.covolume_pos L MeasureTheory.volume
  rw [Extraction.rho,← one_div,lt_div_iff₀ hp] at hr
  rw [detSmall,← sq_abs,← hq]
  nlinarith

namespace Strain

theorem log_lt (S : Strain T) (hu : S.μ ≤ 1/32) (he : detSmall T)
    (kl : 23 ≤ K) (ku : K ≤ 34.4) (hb : ∀ i, S.δ i ≤ K) :
    logEdge K S.μ < Real.log (400/289) := by
  have hp : 0 < LinearMap.det T.toLinearMap ^ 2 := by
    rw [S.diag.det]
    exact prod_pos (fun i _ => S.det_pos hu i)
  exact lt_of_le_of_lt (S.compare_det hu kl ku hb) (Real.log_lt_log hp he)

theorem first_cut (S : Strain T) (ht : traceH T.toLinearMap < 0.735)
    (he : detSmall T) : S.μ < 1/40 := by
  have hu : S.μ ≤ 1/32 := by linarith [S.trace]
  by_contra! hl
  exact (S.log_lt hu he (K := 34.4) (by norm_num) le_rfl (fun i => (S.below i).le)).asymm
    (logEdge_gt (by norm_num) le_rfl (by norm_num) hl log_left40 log_right40 hu)

theorem second_cut (S : Strain T) (hu : S.μ ≤ 1/32)
    (he : detSmall T) (hb : ∀ i, S.δ i ≤ 23) : S.μ < 1/56 := by
  by_contra! hl
  exact (S.log_lt hu he le_rfl (by norm_num) hb).asymm
    (logEdge_gt le_rfl (by norm_num) (by norm_num) hl log_left56 log_right56 hu)

end Strain

end
end Leech24.Rigidity
