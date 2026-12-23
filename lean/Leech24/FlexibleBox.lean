import Leech24.FlexibleSelection

/-!
# One-sided feasible directions and the enlarged slab bound
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Voronoi
open Real (sqrt)
variable {L : Submodule ℤ Space} {x y w p : Space} {s : ℝ}

open Filter
open scoped Topology
variable {u d : Space}

theorem corner_support [DiscreteTopology L] (hc : CoversSq (L : Set Space) 2.000001)
    (hp : p ∈ face L w) (hm : maximizes (face L w) d p)
    (he : ⟪w,u⟫ = 0) (hu : ∀ x ∈ active L p, ⟪u,x⟫ ≤ 0) : ⟪d,u⟫ ≤ 0 := by
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ Relaxed.short L, 0 < t → 2*⟪p+t • u,x⟫ ≤ q x := by
    apply (Relaxed.short_finite L).eventually_all.mpr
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
    refine ⟨Relaxed.short_test hc (fun x hx => h₁ x hx h₂),?_⟩
    rw [inner_add_right,real_inner_smul_right,he,mul_zero,add_zero,hp.2]
  have ha := hm _ hh
  rw [inner_add_right,real_inner_smul_right] at ha
  exact nonpos_of_mul_nonpos_right (by linarith only [ha] : t*⟪d,u⟫ ≤ 0) h₂


variable {b : Ax → Space}

theorem Selected.control (h : Selected L w s b)
    (hy : y ∈ Box (φ w ∘ b) (tilt w ∘ b) s)
    (hx : x ∈ visible L w) : 2*⟪y,φ w x⟫ ≤ tilt w x+s := by
  obtain ⟨i,hi|hi⟩ := h.all x hx
  · rw [hi]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans (hy i)
  rw [hi,φ_neg,inner_neg_right,show tilt w (w-b i) = tilt w (b i) by
      rw [tilt,φ_neg,q_neg]; rfl]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) zero_le_two).trans (hy i)

theorem Selected.bounds [DiscreteTopology L] (h : Selected L w s b)
    (hy : y ∈ Box (φ w ∘ b) (tilt w ∘ b) s) : q y ≤ room s := by
  obtain ⟨p,hp,hm⟩ := Relaxed.max_at_vertex h.gap.covers h.gap.face_has y
  have ht := hy 0
  rw [Function.comp_apply,Function.comp_apply,h.start,h.gap.negative] at ht
  have he : ⟪y-φ w p,φ w w⟫ = 0 := by
    have hw := φ_sign h.gap.len hp.1 (face_active h.gap.mem hp.1)
    rw [h.gap.negative] at hw
    rw [inner_sub_left]
    linarith only [ht,hw,le_abs_self ⟪y,φ w w⟫,neg_le_abs ⟪y,φ w w⟫]
  have hi (x : Space) (hx : x ∈ active L p) : ⟪y-φ w p,x⟫ ≤ 0 := by
    by_cases hn : x = 0
    · simp [hn]
    apply (φ_feasible (x := x) he ?_).2
    rw [inner_sub_left]
    linarith only [h.control hy ⟨hn,p,hp,hx⟩,φ_sign h.gap.len hp.1 hx]
  have ha := corner_support h.gap.covers hp.1 hm (φ_feasible he he.le).1 hi
  rw [inner_sub_right,real_inner_self_eq_norm_sq,← q] at ha
  linarith only [ha,q_sub y (φ w p),q_nonneg (y-φ w p),h.gap.center hp.1]

end
end Leech24.Extraction.Flexible
