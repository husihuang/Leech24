import Leech24.ModelQuotient

/-!
# A complete and irredundant list of the 8192 cosets
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C : Submodule (ZMod 2) Word}

def modelRep (t : Bool × C) := if t.1 then shift + half t.2.val else half t.2.val

theorem modelRep_mem (hC : Golay C) (t : Bool × C) : modelRep t ∈ hC.halfLattice := by
  have hc : Inner C (half t.2.val) := ⟨_,t.2.property,0,by simp,by simp⟩
  unfold modelRep
  split
  · exact Or.inr (outer_iff.mpr ⟨_,hc,rfl⟩)
  · exact Or.inl hc

theorem modelRep_full (hC : Golay C) (x : Space) (hx : x ∈ hC.halfLattice) :
    ∃ t : Bool × C, x-modelRep t ∈ grid := by
  rcases hx with ⟨c,hc,z,hz,rfl⟩|hx
  · refine ⟨(false,⟨c,hc⟩),?_⟩
    change half c+iv z-half c ∈ grid
    rw [add_sub_cancel_left,iv_grid]; exact hz
  · obtain ⟨_,⟨c,hc,z,hz,rfl⟩,rfl⟩ := outer_iff.mp hx
    refine ⟨(true,⟨c,hc⟩),?_⟩
    change shift+(half c+iv z)-(shift+half c) ∈ grid
    rw [add_sub_add_left_eq_sub,add_sub_cancel_left,iv_grid]; exact hz

theorem modelRep_cross (c d : Word) : half c-(shift+half d) ∉ grid := by
  rintro ⟨z,h,_⟩
  apply mixed_cosets c d 0 (unitZ 0+z)
  rw [map_zero,add_zero,map_add]
  rw [shift] at h
  rw [← h]
  abel

theorem modelRep_unique (s t : Bool × C) (h : modelRep s-modelRep t ∈ grid) :
    s=t := by
  rcases s with ⟨_ | _,c⟩ <;> rcases t with ⟨_ | _,d⟩
  · obtain ⟨z,hz,_⟩ := grid_iff.mp h
    exact Prod.ext rfl (Subtype.ext (half_unique hz))
  · exact (modelRep_cross _ _ h).elim
  · exact (modelRep_cross _ _ ((neg_sub _ _ : -(modelRep (true,c)-modelRep (false,d)) =
      modelRep (false,d)-modelRep (true,c)) ▸ grid.neg_mem h)).elim
  · obtain ⟨z,hz,_⟩ := grid_iff.mp h
    change shift+half c.val-(shift+half d.val) = _ at hz
    rw [add_sub_add_left_eq_sub] at hz
    exact Prod.ext rfl (Subtype.ext (half_unique hz))

theorem Golay.index (hC : Golay C) :
    grid.toAddSubgroup.relIndex hC.halfLattice.toAddSubgroup = 8192 := by
  rw [relIndex_of_reps _ _ modelRep (modelRep_mem hC) (modelRep_full hC) modelRep_unique,
    Nat.card_prod,hC.size,Nat.card_eq_fintype_card,Fintype.card_bool]

end
end Leech24.Frame
