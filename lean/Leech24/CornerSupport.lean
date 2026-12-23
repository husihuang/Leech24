import Leech24.AllFacetLines

/-!
# Support inequalities for directions feasible at a single corner
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
open Voronoi
open Real (sqrt)
variable {L : Submodule ℤ Space} {x y w p : Space} {s : ℝ}
open Filter
open scoped Topology
variable {u d : Space}

theorem corner_support [DiscreteTopology L] (hc : CoversSq (L : Set Space) 2)
    (hp : p ∈ face L w) (hm : maximizes (face L w) d p)
    (he : ⟪w,u⟫ = 0) (hu : ∀ x ∈ active L p, ⟪u,x⟫ ≤ 0) : ⟪d,u⟫ ≤ 0 := by
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ short L, 0 < t → 2*⟪p+t • u,x⟫ ≤ q x := by
    apply (short_finite L).eventually_all.mpr
    intro x hx
    rcases (hp.1 x hx.1).eq_or_lt with hh | hh
    · refine Eventually.of_forall fun t ht => ?_
      rw [inner_add_left,real_inner_smul_left]
      linarith only [hh,mul_nonpos_of_nonneg_of_nonpos ht.le (hu x ⟨hx.1,hh⟩)]
    have hcont : Continuous (fun t : ℝ => 2*⟪p+t • u,x⟫) := by fun_prop
    have hzero : 2*⟪p+(0:ℝ) • u,x⟫ < q x := by simpa using hh
    exact ((hcont.continuousAt (x := 0)).eventually (gt_mem_nhds hzero)).mono
        fun _ h _ => h.le
  have ht' := ht.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,h₁,h₂⟩ := (ht'.and self_mem_nhdsWithin).exists
  have hh : p+t • u ∈ face L w := by
    refine ⟨short_test hc (fun x hx => h₁ x hx h₂),?_⟩
    rw [inner_add_right,real_inner_smul_right,he,mul_zero,add_zero,hp.2]
  have ha := hm _ hh
  rw [inner_add_right,real_inner_smul_right] at ha
  exact nonpos_of_mul_nonpos_right (by linarith only [ha] : t*⟪d,u⟫ ≤ 0) h₂

theorem φ_feasible (hw : ⟪u,φ w w⟫ = 0) (hx : ⟪u,φ w x⟫ ≤ 0) :
    ⟪w,u⟫ = 0 ∧ ⟪u,x⟫ ≤ 0 := by
  simp only [φ,real_inner_smul_right,inner_sub_right] at hw hx
  have he := (mul_eq_zero.mp hw).resolve_left (by positivity)
  have ht := nonpos_of_mul_nonpos_right hx (by positivity : 0 < (sqrt 2)⁻¹)
  rw [real_inner_comm u w]; constructor <;> linarith

end
end Leech24.Extraction
