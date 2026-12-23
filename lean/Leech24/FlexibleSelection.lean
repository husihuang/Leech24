import Leech24.FlexibleFacet

/-!
# Selecting all active lines from one vertex
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Voronoi
open Real (sqrt)
variable {L : Submodule ℤ Space} {x y w p : Space} {s : ℝ}

variable [DiscreteTopology L]

theorem Gap.max_visible (h : Gap L w s) :
    ∃ p ∈ corners L w, ∃ x ∈ active L p, x ≠ 0 ∧ ∀ y ∈ visible L w, tilt w y ≤ tilt w x := by
  obtain ⟨z,hz,_⟩ := Relaxed.max_at_vertex h.covers h.face_has 0
  have hw : w ∈ visible L w := ⟨h.ne,z,hz,face_active h.mem hz.1⟩
  have hf : (visible L w).Finite := by
    refine (Relaxed.short_finite L).subset ?_
    rintro x ⟨_,p,hp,hx⟩
    exact Relaxed.active_short h.covers hp.1.1 hx
  obtain ⟨x,hx,ha⟩ := hf.toFinset.exists_max_image (tilt w) ⟨w,hf.mem_toFinset.mpr hw⟩
  obtain ⟨hn,p,hp,hx⟩ := hf.mem_toFinset.mp hx
  exact ⟨p,hp,x,hx,hn,fun y hy => ha y (hf.mem_toFinset.mpr hy)⟩

theorem Gap.select (h : Gap L w s) :
    ∃ p ∈ corners L w, ∃ b : Ax → Space, Function.Injective b ∧ b 0 = w ∧
    (∀ i, b i ∈ active L p ∧ b i ≠ 0) ∧
    ∃ m, ∀ y ∈ visible L w, tilt w y ≤ tilt w (b m) := by
  obtain ⟨p,hp,x,hx,hn,he⟩ := h.max_visible
  have ha := face_active h.mem hp.1
  have hf := Relaxed.active_finite h.covers hp.1.1
  have ht : 24 ≤ (active L p \ {0}).ncard := by
    have hb := Relaxed.facet_count h.covers hp ha
    rw [← Set.ncard_diff_singleton_add_one (active_zero L p) hf] at hb
    simp only [Space,Ax,finrank_euclideanSpace,Fintype.card_fin] at hb
    omega
  obtain ⟨b,hb,hw,⟨m,hm⟩,hi⟩ := enumerate_subset hf.diff ht ⟨ha,h.ne⟩ ⟨hx,hn⟩
  exact ⟨p,hp,b,hb,hw,hi,m,by rw [hm]; exact he⟩

structure Selected (L : Submodule ℤ Space) (w : Space) (s : ℝ) (b : Ax → Space) : Prop where
  gap : Gap L w s
  start : b 0 = w
  mem : ∀ i, b i ∈ L
  cols : Columns (φ w ∘ b) (tilt w ∘ b) s
  all : ∀ y ∈ visible L w, ∃ i, y = b i ∨ y = w-b i

theorem Gap.chosen (h : Gap L w s) :
    ∃ b, Selected L w s b := by
  obtain ⟨p,hp,b,hb,hw,hi,m,hm⟩ := h.select
  have hmemb (i : Ax) := (hi i).1.1
  have ha : Columns (φ w ∘ b) (tilt w ∘ b) s := by
    refine ⟨⟨h.pos,h.small,?_,?_,fun i => h.upper hp.1 (hi i).1⟩,
      fun i => φ_norm w (b i),?_⟩
    · rw [Function.comp_apply,hw,h.negative]
    · intro i hn
      exact h.positive (hmemb i) (hi i).2 (fun he => hn (hb (he.trans hw.symm)))
    intro i j hn
    exact φ_pair h.min h.mem (hmemb i) (hmemb j) (hb.ne hn)
      (h.distinct hp.1 (hi i).1 (hi j).1 (hi i).2 (hi j).2)
  refine ⟨b,h,hw,hmemb,ha,?_⟩
  intro y hy
  by_contra! he
  have ht : y ∈ L := by
    obtain ⟨_,_,_,hy⟩ := hy
    exact hy.1
  have hw' : y ≠ w := by rw [← hw]; exact (he 0).1
  exact ha.no_extra (h.center hp.1) (fun i => φ_sign h.len hp.1 (hi i).1) m
    (h.pos.le.trans (h.positive ht hy.1 hw')) (hm y hy) (φ_norm w y)
    (fun i => φ_pair h.min h.mem ht (hmemb i) (he i).1 (he i).2)

omit [DiscreteTopology L] in
theorem Selected.source {b : Ax → Space} (h : Selected L w s b) :
    Sourced L (φ w ∘ b) := by
  refine ⟨w,h.gap.mem,fun i => ?_⟩
  rw [Function.comp_apply,φ,smul_inv_smul₀ (by positivity),sub_add_cancel]
  exact h.mem i

end
end Leech24.Extraction.Flexible
