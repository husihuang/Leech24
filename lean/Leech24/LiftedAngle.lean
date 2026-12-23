import Leech24.LiftedIntegrals

/-!
# Angular estimate for the original simplices with a relaxed covering bound
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Real
variable {w : Node → Space} {i j : Node} {P : Diagram}

open MeasureTheory Angle.Vertex
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {a b α μ : ℝ} {A : Nodes} {B : Edges}

theorem Fits.angles {Ψ : Type*} [MeasurableSpace Ψ] {η : Measure Ψ}
    [IsProbabilityMeasure η] (hw : Fits P w) (hμ : Good μ) (he : EdgeTrace α)
    (ha : P.vertexCone w ν μ A) (hb : P.edgeCone w η α B) :
    1 - 12*τ*log fac < τ*log (av A) + fac^12*ea B := by
  have hA i := (ha i).1
  have ha' i := mul_pos (pow_pos fac_pos 12) (hA i)
  let C : Nodes := fun i => fac^12 * A i
  let D : Edges := fun i j => fac^p * B i j
  have h₁ : P.vertex₁ ≤ log (av C) := P.vertex_A4a hμ ha' (hw.vertex_raw ha)
  have h₂ : P.vertex₂ ≤ log (av C) := P.vertex_A4b hμ ha' (hw.vertex_raw ha)
  have hd : P.EdgeIntegral η he.data D := hw.edge_data he hb
  have hv : 1 < τ*log (av C)+ea D := by
    rcases P.Z_nonneg.eq_or_lt with hz|hz
    · have hτ := mul_nonneg (show 0 ≤ τ by norm_num [τ]) (P.vertex₁_nonneg.trans h₁)
      linarith only [hτ,hd.regular hz.symm]
    · linarith only [P.strict_nonregular he.data hz h₁ h₂ hd.lower hd.nonneg,P.D_nonneg,hz]
  have ha0 := av_pos hA
  have hb0 : 0 ≤ ea B := ea_nonneg fun i j h => (hb i j h).1.le
  have hle : fac^p ≤ fac^12 := by
    have h := Real.rpow_le_rpow_of_exponent_le fac_ge (by norm_num [p] : p ≤ (12:ℝ))
    rwa [Real.rpow_ofNat] at h
  unfold C D at hv
  rw [av_mul,ea_mul,log_mul (pow_pos fac_pos _).ne' ha0.ne',log_pow] at hv
  norm_num only [Nat.cast_ofNat] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right hle hb0]

end
end Leech24.Lifted
