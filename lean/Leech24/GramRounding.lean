import Leech24.GlobalStability
import Mathlib.Algebra.Order.Round

/-!
# Rounding the Gram matrix of the recovered shell
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}


open Frame.Shell Extraction Rigidity

variable {v w : Space}

theorem inner_error (he : distortion P ≤ b) (hv : v ∈ shell4) (hw : w ∈ shell4) :
    |⟪P v,P w⟫ - ⟪v,w⟫| ≤ 4*b := by
  have ha := distortion_bounds he (v+w)
  have hs := distortion_bounds he (v-w)
  rw [map_add,q_add,q_add,(mem_sphere.mp hv).2,(mem_sphere.mp hw).2] at ha
  rw [map_sub,q_sub,q_sub,(mem_sphere.mp hv).2,(mem_sphere.mp hw).2] at hs
  exact abs_le.mpr ⟨by linarith only [ha.1,hs.2],by linarith only [ha.2,hs.1]⟩

theorem round_close {a : ℝ} {k : ℤ} (h : |a-k| < 1/2) : round a = k := by
  have hz : round (a-k) = 0 := round_eq_zero_iff.mpr
    ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩
  rw [round_sub_intCast] at hz
  exact sub_eq_zero.mp hz

theorem recover_pair (he : distortion P ≤ 1/10) (hv : v ∈ shell4) (hw : w ∈ shell4) :
    (round ⟪P v,P w⟫ : ℝ) = ⟪v,w⟫ := by
  obtain ⟨k,hk⟩ := standard_even.self_dual_subset (mem_sphere.mp hv).1 _ (mem_sphere.mp hw).1
  have h := inner_error he hv hw
  rw [hk] at h ⊢
  rw [round_close (k := k) (a := ⟪P v,P w⟫) (by linarith only [h])]

omit [IsZLattice ℝ L] in
theorem matching (h : Carries P L) (he : distortion P ≤ 1/10) :
    ∃ e : ↥shell4 ≃ ↥(shortSet L), ∀ v, (e v).val = P v.val := by
  let f : ↥shell4 → ↥(shortSet L) := fun v => ⟨P v.val,(short_iff h he).mpr v.property⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ hh => Subtype.ext (P.injective (congrArg Subtype.val hh))
    intro y
    obtain ⟨x,hx⟩ := P.surjective y.val
    exact ⟨⟨x,(short_iff h he).mp (hx.symm ▸ y.property)⟩,Subtype.ext hx⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩

theorem near_gram (hm : MinSq (L : Set Space) 4) (hc : nearRange L) :
    Submodule.span ℤ (shortSet L : Set Space) = L ∧
    ∃ e : ↥shell4 ≃ ↥(shortSet L), ∀ v w,
      |⟪(e v).val,(e w).val⟫ - ⟪v.val,w.val⟫| ≤ 48*(coveringRadius L^2-2) ∧
      (round ⟪(e v).val,(e w).val⟫ : ℝ) = ⟪v.val,w.val⟫ := by
  obtain ⟨P,hp,he⟩ := minimizer_exists L
  obtain ⟨hl,hu⟩ := near_distance hm hc
  have ht : distortion P ≤ 1/10 := he.trans_le (hl.trans (by linarith only [hu]))
  obtain ⟨e,he'⟩ := matching hp ht
  refine ⟨short_generates hp ht,e,fun v w => ?_⟩
  rw [he',he']
  exact ⟨(inner_error (he.trans_le hl) v.property w.property).trans (by linarith),
    recover_pair ht v.property w.property⟩

end
end Leech24.Stability
