import Leech24.RootLaw
import Leech24.GolayPolynomial

/-!
# The exact packing and covering radii of the polynomial Leech lattice
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



theorem Golay.covers {C : Submodule (ZMod 2) Word} (h : Golay C) :
    CoversSq (h.lattice : Set Space) 2 :=
  Cover.cover_of_root_moment HarmonicTheta.root_moment h

namespace Standard

theorem standard_covers : CoversSq (Λ : Set Space) 2 := star_golay.covers

theorem covering_sq : IsLeast {r : ℝ | CoversSq (Λ : Set Space) r} 2 := by
  refine ⟨standard_covers,fun r hr => ?_⟩
  obtain ⟨x,hx,hq⟩ := hr (axisHole 0)
  exact (standard_hole 0 x hx).trans hq

theorem minimum_sq : IsGreatest {m : ℝ | MinSq (Λ : Set Space) m} 4 := by
  refine ⟨standard_min,fun m hm => ?_⟩
  obtain ⟨hx,hq⟩ := standard_root
  exact (hm rootVec hx (fun h => by rw [h,q_zero] at hq; norm_num at hq)).trans hq.le

theorem covering_radius : IsLeast
    {r : ℝ | ∀ p : Space, ∃ x ∈ Λ, ‖p - x‖ ≤ r} (Real.sqrt 2) := by
  constructor
  · intro p
    obtain ⟨x,hx,hq⟩ := standard_covers p
    exact ⟨x,hx,Real.le_sqrt_of_sq_le hq⟩
  intro r hr
  obtain ⟨x,hx,hq⟩ := hr (axisHole 0)
  refine le_trans ?_ hq
  exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,standard_hole 0 x hx⟩)

theorem packing_radius : IsGreatest
    {r : ℝ | ∀ x ∈ Λ, x ≠ 0 → 2*r ≤ ‖x‖} 1 := by
  constructor
  · intro x hx hn
    have he : 4 ≤ ‖x‖^2 := standard_min x hx hn
    nlinarith [norm_nonneg x]
  intro r hr
  obtain ⟨hx,hq⟩ := standard_root
  have he := hr rootVec hx (fun h => by rw [h,q_zero] at hq; norm_num at hq)
  unfold q at hq
  nlinarith

end Standard

end
end Leech24.Frame
