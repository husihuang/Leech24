import Leech24.NearContactEnvelope
import Leech24.PullExchange

/-!
# Relaxed covering bound. Empty spheres with compatible lexicographic faces
-/
namespace Leech24.Tiling.Near
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

def shellAt (L : Submodule ℤ Space) (c : Space) (d : ℝ) :=
  {z ∈ L | q (c-z) = d}

structure Legal (L : Submodule ℤ Space) (w : Node → Space) : Prop where
  ind : AffineIndependent ℝ w
  mem : ∀ i, w i ∈ L
  ball : ∃ c : Space, ∃ d : ℝ, d ≤ 2.000001 ∧ (∀ z ∈ L, d ≤ q (c-z)) ∧
    (∀ i, q (c-w i) = d) ∧ Pull (shellAt L c d) w

theorem Legal.upper (h : Legal L w) (i j : Node) : q (w j-w i) ≤ 8.000004 := by
  obtain ⟨c,d,hd,_,he,_⟩ := h.ball
  have hh := q_parallelogram (c-w i) (c-w j)
  rw [sub_sub_sub_cancel_left,he,he] at hh
  linarith only [hd,hh,q_nonneg ((c-w i)+(c-w j))]

theorem shift_ind (h : AffineIndependent ℝ w) (c : Space) :
    AffineIndependent ℝ (shift c w) := by
  rw [affineIndependent_iff_linearIndependent_vsub _ _ 0] at h ⊢
  simpa only [shift,vsub_eq_sub,add_sub_add_left_eq_sub] using h

theorem Legal.translate (h : Legal L w) (hz : z ∈ L) : Legal L (shift z w) := by
  obtain ⟨c,d,hd,hb,he,hp⟩ := h.ball
  have hh (a : Space) : z+c-a = c-(-z+a) := by abel
  refine ⟨shift_ind h.ind _,fun k => L.add_mem hz (h.mem k),z+c,d,hd,?_,?_,?_⟩
  · intro a ha
    rw [hh]
    exact hb _ (L.add_mem (L.neg_mem hz) ha)
  · intro i
    rw [shift,add_sub_add_left_eq_sub,he]
  · apply hp.shifted
    rintro a ⟨ha,he⟩
    exact ⟨L.add_mem (L.neg_mem hz) ha,by rw [← hh,he]⟩

theorem delaunay_cover [DiscreteTopology L] (hc : CoversSq (L : Set Space) 2.000001) (hg : general L x) :
    ∃ w, Legal L w ∧ x ∈ inside w := by
  obtain ⟨S⟩ := supports hc x
  letI : Fintype S.contact := S.finite.fintype
  obtain ⟨u,hu⟩ := selected S.finite (S.hull hc)
  have hc' := hu.card hg (fun k => k.property.1)
  let e : Node ≃ used u := Fintype.equivOfCardEq (by simp [Node,hc'])
  let w := fun i => (e i).val.val
  let p := fun i => u (e i).val
  have hi : AffineIndependent ℝ w := (affineIndependent_equiv e).mpr hu.independent
  refine ⟨w,⟨hi,fun i => (e i).val.property.1,S.center,S.r2,S.le.bound hc,S.le,
    fun i => (e i).val.property.2,hu.pull (fun i => ⟨_,rfl,(e i).property⟩)⟩,
    p,fun i => (e i).property,?_,?_⟩
  · exact (e.sum_comp (fun a => u a.val)).trans hu.sum_one
  · exact (e.sum_comp (fun a => u a.val • a.val.val)).trans
      ((hu.remove (fun i => i.val)).trans hu.valid.2)

end
end Leech24.Tiling.Near
