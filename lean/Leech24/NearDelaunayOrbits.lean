import Leech24.NearEdgeMidpoint

/-!
# Relaxed covering bound. Finite representatives anchored at their first lattice site
-/
namespace Leech24.Tiling.Near
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

def anchored (w : Node → Space) :=
  0 ∈ range w ∧ ∀ i, key 0 ≤ key (w i)

def orbitSets (L : Submodule ℤ Space) :=
  {s : Set Space | ∃ w, Legal L w ∧ anchored w ∧ range w = s}

abbrev Orbit (L : Submodule ℤ Space) := ↥(orbitSets L)

theorem orbit_finite (L : Submodule ℤ Space) [DiscreteTopology L] :
    (orbitSets L).Finite := by
  refine (finite_balls L 8.000004).powerset.subset ?_
  rintro _ ⟨w,hw,⟨⟨i,hi⟩,_⟩,rfl⟩ _ ⟨j,rfl⟩
  exact ⟨hw.mem j,by simpa only [hi,sub_zero] using hw.upper i j⟩

instance orbitFintype (L : Submodule ℤ Space) [DiscreteTopology L] :
    Fintype (Orbit L) := (orbit_finite L).fintype

def sites (k : Orbit L) : Node → Space := k.property.choose

theorem sites_legal (k : Orbit L) : Legal L (sites k) := k.property.choose_spec.1
theorem sites_anchor (k : Orbit L) : anchored (sites k) := k.property.choose_spec.2.1
theorem sites_range (k : Orbit L) : range (sites k) = k.val := k.property.choose_spec.2.2

theorem shift_cancel (z : Space) (w : Node → Space) : shift (-z) (shift z w) = w :=
  funext fun _ => neg_add_cancel_left _ _

theorem shift_in (x z : Space) (w : Node → Space) :
    z+x ∈ inside (shift z w) ↔ x ∈ inside w := by
  constructor
  · rintro ⟨p,hp,hs,he⟩
    change bary (shift z w) p = z+x at he
    rw [bary_shift z _ (show p ∈ stdSimplex ℝ Node from ⟨fun i => (hp i).le,hs⟩)] at he
    exact ⟨p,hp,hs,add_left_cancel he⟩
  · rintro ⟨p,hp,hs,rfl⟩
    exact ⟨p,hp,hs,bary_shift z w ⟨fun i => (hp i).le,hs⟩⟩

theorem inside_range (hw : Function.Injective w) (hb : Function.Injective b)
    (he : range w = range b) (hx : x ∈ inside w) : x ∈ inside b := by
  let ew := Equiv.ofInjective w hw
  let eb := Equiv.ofInjective b hb
  let e := (eb.trans (Equiv.setCongr he.symm)).trans ew.symm
  have hf (k) : w (e k) = b k := by
    exact congrArg Subtype.val (ew.apply_symm_apply (Equiv.setCongr he.symm (eb k)))
  obtain ⟨p,hp,hs,rfl⟩ := hx
  refine ⟨fun i => p (e i),fun i => hp _,(e.sum_comp p).trans hs,?_⟩
  simp_rw [← hf]
  exact e.sum_comp (fun i => p i • w i)

theorem Legal.anchor (hw : Legal L w) (hx : x ∈ inside w) :
    ∃ z ∈ L, ∃ k : Orbit L, z+x ∈ inside (sites k) := by
  obtain ⟨i,_,hm⟩ := Finset.univ.exists_min_image (fun i => key (w i)) Finset.univ_nonempty
  have hz := L.neg_mem (hw.mem i)
  let b := shift (-w i) w
  have hb := hw.translate hz
  have ha : anchored b := by
    refine ⟨⟨i,neg_add_cancel _⟩,fun j => ?_⟩
    have hh := add_le_add_left (hm j (Finset.mem_univ j)) (key (-w i))
    simpa only [← key_add,neg_add_cancel,b,shift] using hh
  let k : Orbit L := ⟨range b,b,hb,ha,rfl⟩
  exact ⟨_,hz,k,inside_range hb.ind.injective (sites_legal k).ind.injective
    (sites_range k).symm ((shift_in _ _ _).mpr hx)⟩

end
end Leech24.Tiling.Near
