import Leech24.FacetEntry

/-!
# Selecting a vertex and twenty-four labelled active columns
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
open Voronoi
open Real (sqrt)
variable {L : Submodule ℤ Space} {x y w p : Space} {s : ℝ}

def visible (L : Submodule ℤ Space) (w : Space) :=
  {x : Space | x ≠ 0 ∧ ∃ p ∈ corners L w, x ∈ active L p}

theorem enumerate_subset {A : Set Space} (ha : A.Finite) (hs : 24 ≤ A.ncard)
    (hw : w ∈ A) (hx : x ∈ A) :
    ∃ b : Ax → Space, Function.Injective b ∧ b 0 = w ∧ x ∈ Set.range b ∧ ∀ i, b i ∈ A := by
  have hS : ({w,x} : Finset Space) ⊆ ha.toFinset := by
    intro y hy
    apply ha.mem_toFinset.mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl <;> assumption
  have hh : ({w,x} : Finset Space).card ≤ 24 :=
    (Finset.card_insert_le _ _).trans (by simp)
  rw [Set.ncard_eq_toFinset_card _ ha] at hs
  obtain ⟨B,hwx,hB,hc⟩ := Finset.exists_subsuperset_card_eq hS hh hs
  let e : Ax ≃ ↥B := (Finset.equivFinOfCardEq hc).symm
  let a : ↥B := ⟨w,hwx (by simp)⟩
  let u := e.trans (Equiv.swap (e 0) a)
  refine ⟨fun i => (u i).val,Subtype.val_injective.comp u.injective,?_,?_,?_⟩
  · simp [u,a]
  · have hb : x ∈ B := hwx (by simp)
    exact ⟨u.symm ⟨x,hb⟩,by simp⟩
  intro i
  exact ha.mem_toFinset.mp (hB (u i).property)

variable [DiscreteTopology L]

theorem Gap.max_visible (h : Gap L w s) :
    ∃ p ∈ corners L w, ∃ x ∈ active L p, x ≠ 0 ∧ ∀ y ∈ visible L w, tilt w y ≤ tilt w x := by
  obtain ⟨z,hz,_⟩ := max_at_vertex h.covers h.face_has 0
  have hw : w ∈ visible L w := ⟨h.ne,z,hz,face_active h.mem hz.1⟩
  have hf : (visible L w).Finite := by
    refine (short_finite L).subset ?_
    rintro x ⟨_,p,hp,hx⟩
    exact active_short h.covers hp.1.1 hx
  obtain ⟨x,hx,ha⟩ := hf.toFinset.exists_max_image (tilt w) ⟨w,hf.mem_toFinset.mpr hw⟩
  obtain ⟨hn,p,hp,hx⟩ := hf.mem_toFinset.mp hx
  exact ⟨p,hp,x,hx,hn,fun y hy => ha y (hf.mem_toFinset.mpr hy)⟩

theorem Gap.select (h : Gap L w s) :
    ∃ p ∈ corners L w, ∃ b : Ax → Space, Function.Injective b ∧ b 0 = w ∧
    (∀ i, b i ∈ active L p ∧ b i ≠ 0) ∧
    ∃ m, ∀ y ∈ visible L w, tilt w y ≤ tilt w (b m) := by
  obtain ⟨p,hp,x,hx,hn,he⟩ := h.max_visible
  have ha := face_active h.mem hp.1
  have hf := active_finite h.covers hp.1.1
  have ht : 24 ≤ (active L p \ {0}).ncard := by
    have hb := facet_count h.covers hp ha
    rw [← Set.ncard_diff_singleton_add_one (active_zero L p) hf] at hb
    simp only [Space,Ax,finrank_euclideanSpace,Fintype.card_fin] at hb
    omega
  obtain ⟨b,hb,hw,⟨m,hm⟩,hi⟩ := enumerate_subset hf.diff ht ⟨ha,h.ne⟩ ⟨hx,hn⟩
  exact ⟨p,hp,b,hb,hw,hi,m,by rw [hm]; exact he⟩

end
end Leech24.Extraction
