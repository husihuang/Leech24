import Leech24.TraceReduction
import Leech24.ChargeChoice

/-!
# From an arbitrary lattice to the two explicit scalar inequalities
-/
namespace Leech24.Packing
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Extraction Rigidity
variable {L : Submodule ℤ Space} {T : Space ≃L[ℝ] Space}

variable [DiscreteTopology L] [IsZLattice ℝ L]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem carries_image (ht : Carries T L) :
    T '' (Standard.Λ : Set Space) = (L : Set Space) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (ht _).mp hz
  intro hx
  exact ⟨T.symm x,(ht _).mpr (by rw [T.apply_symm_apply]; exact hx),T.apply_symm_apply _⟩

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem carries_min (ht : Carries T L) (hm : MinSq (L : Set Space) 4) :
    PackingMap T :=
  fun x hx hn => hm _ ((ht x).mp hx) (fun h => hn (T.injective (h.trans (map_zero T).symm)))

theorem spectral_alternative (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    ∃ T, Carries T L ∧ (Orthogonal T ∨
      ∃ S : Strain T, DeformedCover T ∧ 56 < S.J ∧ ∃ r, Profitable S r) := by
  obtain ⟨T,ht,ha,hr⟩ := reduction hm hc
  have hp := carries_min ht hm
  refine ⟨T,ht,?_⟩
  rcases trace_alternative hp with ho|hs
  · exact Or.inl ho
  obtain ⟨S⟩ := strain_exists hp hs
  have he := small_det ht (by linarith only [hr])
  have hd : DeformedCover T := by rw [DeformedCover,carries_image ht]; exact hc
  exact Or.inr ⟨S,hd,S.c15 ha he hd,S.choice ha he hd⟩

/-- Only the incompatibility of the profitable spectral row with covering
remains in this formulation. -/
theorem isometry_of_incompatibility
    (hh : ∀ {T : Space ≃L[ℝ] Space} (S : Strain T) (r : Row9),
      Profitable S r → ¬ DeformedCover T)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ x, x ∈ Standard.Λ ↔ U x ∈ L := by
  obtain ⟨T,ht,ho|⟨S,hc',_,r,hp⟩⟩ := spectral_alternative hm hc
  · have he (x : Space) : ‖T.toLinearEquiv x‖ = ‖x‖ := by
      change ‖T x‖ = ‖x‖
      have hh := ho x
      unfold q at hh
      nlinarith [norm_nonneg (T x),norm_nonneg x]
    exact ⟨⟨T.toLinearEquiv,he⟩,ht⟩
  exact (hh S r hp hc').elim

end
end Leech24.Packing
