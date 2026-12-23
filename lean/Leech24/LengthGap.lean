import Leech24.ShortSet
import Leech24.ShellSections

/-!
# The length gap in (G7) and exact rounding of every short-vector inner product
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

open Frame.Shell Rigidity Extraction
variable {v w : Space}

omit [IsZLattice ℝ L] in
theorem gap (h : Carries P L) (hm : MinSq (L : Set Space) 4)
    (he : distortion P ≤ b) (hu : b ≤ 1/10) :
    (shortSet L).card = 196560 ∧
    (∀ x ∈ shortSet L, 4 ≤ q x ∧ q x ≤ 4+4*b) ∧
    (∀ x ∈ L, x ≠ 0 → x ∉ shortSet L → 6-6*b ≤ q x) := by
  have ha := he.trans hu
  refine ⟨?_,?_,?_⟩
  · rw [short_image h ha,card_image_of_injective _ P.injective]
    exact first_card _
  · intro x hx
    obtain ⟨v,rfl⟩ := P.surjective x
    have ht := mem_shortSet.mp hx
    refine ⟨hm _ ht.1 ht.2.1,?_⟩
    have hq := (mem_sphere.mp ((short_iff h ha).mp hx)).2
    have hh := (distortion_bounds he v).2
    rw [hq] at hh
    linarith only [hh]
  intro x hx hn ht
  obtain ⟨v,rfl⟩ := P.surjective x
  have hq := shell_gap ((h v).mpr hx) (fun e => hn (by rw [e,map_zero]))
    (fun e => ht ((short_iff h ha).mpr e))
  have hl := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1-b by linarith only [hu])
  exact le_trans (by linarith only [hl]) (distortion_bounds he v).1

theorem shell_inner_error (he : distortion P ≤ b) (hv : v ∈ shell4) (hw : w ∈ shell4) :
    |⟪P v,P w⟫ - ⟪v,w⟫| ≤ 4*b := by
  have hp := distortion_bounds he (v+w)
  have hn := distortion_bounds he (v-w)
  rw [map_add,q_add,q_add,(mem_sphere.mp hv).2,(mem_sphere.mp hw).2] at hp
  rw [map_sub,q_sub,q_sub,(mem_sphere.mp hv).2,(mem_sphere.mp hw).2] at hn
  exact abs_le.mpr ⟨by linarith only [hp.1,hn.2],by linarith only [hp.2,hn.1]⟩

theorem recover_inner (he : distortion P ≤ 1/10) (hv : v ∈ shell4) (hw : w ∈ shell4) :
    (⌊⟪P v,P w⟫ + 1/2⌋ : ℝ) = ⟪v,w⟫ := by
  obtain ⟨k,hk,_⟩ := integral_range hv hw
  have hh := abs_le.mp (shell_inner_error he hv hw)
  rw [hk]
  apply congrArg Int.cast
  exact Int.floor_eq_iff.mpr ⟨by linarith only [hh.1,hk],by linarith only [hh.2,hk]⟩

end
end Leech24.Stability
