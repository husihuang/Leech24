import Leech24.FrameIndex
import Leech24.FrameRecognition

/-!
# Invariance of the trace under the isometry used in frame recognition
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {F : Space →ₗ[ℝ] Space} {b : OrthonormalBasis Ax ℝ Space} {r : Ax → ℝ}

theorem trace_in_basis (F : Space →ₗ[ℝ] Space) (u : OrthonormalBasis Ax ℝ Space) :
    (∑ i, (q (F (u i))-1)) = traceH F := by
  obtain ⟨b,r,h⟩ := gram_decomp F
  have he := Leech24.moment_trace b (fun i => r i - 1) u
  have hb (i : Ax) : q (b i) = 1 := by simp [q,b.norm_eq_one]
  have hs (x : Space) : ⟪x,x⟫ = q x := real_inner_self_eq_norm_sq x
  have hu (i : Ax) : q (u i) = 1 := by simp [q,u.norm_eq_one]
  simp only [h.error_map,hb,mul_one,inner_sub_right,gram_right,hs,hu,h.trace] at he
  exact he

theorem trace_iso (U : Space ≃ₗᵢ[ℝ] Space) (P : Space ≃L[ℝ] Space) :
    traceH (U.toContinuousLinearEquiv.trans P).toLinearMap = traceH P.toLinearMap := by
  have he := trace_in_basis P.toLinearMap ((EuclideanSpace.basisFun Ax ℝ).map U)
  simp only [OrthonormalBasis.map_apply,standard_basis] at he
  exact he

def SmallImage (L : Submodule ℤ Space) :=
  ∃ T : Space ≃L[ℝ] Space, Carries T L ∧ traceH T.toLinearMap < 735/1000

variable {L : Submodule ℤ Space} {s ρ : ℝ}

theorem Decomposition.recognize [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Decomposition L s) (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (h : DensityData L (rho L)) (hg : Switch.Gap L (8*s))
    {G : Type*} [AddCommGroup G] [Finite G] [Fintype (twoPart G)]
    (p : Projection grid e.N G)
    {d ℓ : ℕ} (hd : Fintype.card (twoPart G) = 2^d)
    (hℓ : p.lifts.radical.card = 2^ℓ) (hj : 20 ≤ d+ℓ) : SmallImage L := by
  have hi : e.index = Nat.card G := p.index
  obtain ⟨hl,hu⟩ := e.index_range h hg
  rw [hi] at hl hu
  obtain ⟨_,U,hU⟩ := frame_recognition e.represents hm hc e.exact_grid p hl hu hd hℓ hj e.window
  refine ⟨_,hU,?_⟩
  rw [trace_iso,e.map_eq,e.data.traceH]
  exact e.data.trace_global

end
end Leech24.Extraction
