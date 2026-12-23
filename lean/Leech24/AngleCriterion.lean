import Leech24.AngleMajorant
import Leech24.DensityConclusion

/-!
# The single lower inequality needed for a full frame dichotomy
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Intermediate Extraction Angle
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

def edgeMass (L : Submodule ℤ Space) := ∑' v : L, Angle.radialW (q v.val)

def AngleBound (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :=
  ZLattice.covolume L * (1 - Angle.τ * Real.log (1.282678/ZLattice.covolume L)) ≤ edgeMass L

theorem angle_criterion {A : Cert.PairData} {w : ℕ} {l : List ℚ}
    (ha : A.Good 4 0 0) (hc : fullChain (Edge.angleTest A w) true 4 0 l = true)
    (ho : A.P0 ≤ 2385693/1000000 ∧ 2006623/1000000 ≤ A.H0)
    (hm : MinSq (L : Set Space) 4) (hr : CoversSq (L : Set Space) 2) :
    edgeMass L ≤ 2.385693 - rho L*2.006623 := by
  have hp : A.P 0 ≤ 2.385693 := by
    rw [← A.real_P0]
    have hh := (Rat.cast_le (K := ℝ)).mpr ho.1
    norm_num at hh ⊢
    exact hh
  have hh : 2.006623 ≤ A.H 0 := by
    rw [← A.real_H0]
    have ht := (Rat.cast_le (K := ℝ)).mpr ho.2
    norm_num at ht ⊢
    exact ht
  have hs := Edge.angle_sum ha hc hm hr
  unfold edgeMass
  linarith only [hp,hs,mul_le_mul_of_nonneg_left hh (rho_pos L).le]

theorem reciprocal_lower (h : AngleBound L)
    (hf : edgeMass L ≤ 2.385693 - rho L*2.006623) :
    ZLattice.covolume L < 1.17582 ∧ 0.85045 < rho L := by
  refine Angle.density_floor (ZLattice.covolume_pos L MeasureTheory.volume) h ?_
  simpa only [rho,div_eq_inv_mul] using hf

open MeasureTheory

theorem angle_of_orbits {K : Type*} [Fintype K] [Nonempty K]
    (C : Cells L K) (hD : C.D = ZLattice.covolume L)
    {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {ν : Measure Ω} {η : Measure Ψ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {α μ : ℝ} {w : K → Node → Space}
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (hw : ∀ k, (C.P k).Realizes (w k)) (hμ : Vertex.Good μ) (he : EdgeTrace α)
    (ha : ∀ k, (C.P k).vertexCone (w k) ν μ (C.A k))
    (hb : ∀ k, (C.P k).edgeCone (w k) η α (C.B k)) : AngleBound L := by
  have h := C.equation2_radial (by simp [Space,Ax]) hm hc hw hμ he ha hb
  rw [hD] at h
  exact h.le

end
end Leech24.Radial
