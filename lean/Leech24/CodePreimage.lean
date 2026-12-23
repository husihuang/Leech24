import Leech24.DualLattice

/-!
# Returning a subspace of parity labels to the original lattice
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates
variable {D H N L : Submodule ℤ Space} {x u : Space}

def precode (c : Projection (twice L) L Word) (B : BCode) : Submodule ℤ Space :=
  AddSubgroup.toIntSubmodule {
    carrier := {x | ∃ hx : x ∈ L, c.π ⟨x,hx⟩ ∈ B}
    zero_mem' := ⟨L.zero_mem,by change c.π 0 ∈ B; rw [map_zero]; exact B.zero_mem⟩
    add_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      refine ⟨L.add_mem hx hy,?_⟩
      change c.π (⟨x,hx⟩+⟨y,hy⟩) ∈ B
      rw [map_add]; exact B.add_mem hx' hy'
    neg_mem' := by
      rintro x ⟨hx,hx'⟩
      refine ⟨L.neg_mem hx,?_⟩
      change c.π (-⟨x,hx⟩) ∈ B
      rw [map_neg]; exact B.neg_mem hx' }

variable (c : Projection (twice L) L Word) (B : BCode)

theorem precode_iff : x ∈ precode c B ↔ ∃ hx : x ∈ L, c.π ⟨x,hx⟩ ∈ B := Iff.rfl

theorem precode_le : precode c B ≤ L := fun _ hx => ((precode_iff c B).mp hx).choose

theorem twice_precode : twice L ≤ precode c B := by
  intro x hx
  refine (precode_iff c B).mpr ⟨c.sub hx,?_⟩
  rw [(c.kernel _).mpr hx]; exact B.zero_mem

def codeProjection : Projection (twice L) (precode c B) B where
  sub := twice_precode c B
  π := {
    toFun x := ⟨c.π ⟨x.val,precode_le c B x.property⟩,((precode_iff c B).mp x.property).choose_spec⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' x y := Subtype.ext (map_add c.π ⟨x.val,precode_le c B x.property⟩
      ⟨y.val,precode_le c B y.property⟩) }
  onto := by
    intro z
    obtain ⟨x,hx⟩ := c.onto z.val
    exact ⟨⟨x.val,(precode_iff c B).mpr ⟨x.property,hx.symm ▸ z.property⟩⟩,Subtype.ext hx⟩
  kernel x := Subtype.ext_iff.trans (c.kernel _)

theorem precode_index [DiscreteTopology L] [IsZLattice ℝ L]
    {j : ℕ} (hj : j ≤ 24) (hb : Nat.card B = 2^(24-j)) :
    (precode c B).toAddSubgroup.relIndex L.toAddSubgroup = 2^j := by
  have h := AddSubgroup.relIndex_mul_relIndex _ _ _
    (show (twice L).toAddSubgroup ≤ (precode c B).toAddSubgroup from twice_precode c B)
    (show (precode c B).toAddSubgroup ≤ L.toAddSubgroup from precode_le c B)
  rw [twice_index,show finrank ℝ Space = 24 by simp [Space,Ax],(codeProjection c B).index,hb] at h
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(24-j))
  rw [h,← pow_add,Nat.sub_add_cancel hj]

end
end Leech24.Intermediate
