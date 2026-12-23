import Leech24.SubspaceSize

/-!
# The loss in passing from the grid to the full parity group
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates
variable {D H N L : Submodule ℤ Space} {x u : Space}
variable {X Y G : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup G]
variable {A B : Submodule ℤ Space}

def includeMap (c : Projection A D X) (b : Projection B N Y) (h : D ≤ N) (k : A ≤ B) :
    X →+ Y :=
  AddMonoidHom.mk' (fun x => b.π ⟨c.rep x,h (c.rep_mem x)⟩) (by
    intro x y
    rw [← map_add,b.same]
    obtain ⟨z,hz,he⟩ := c.rep_add x y
    change c.rep (x+y) - (c.rep x + c.rep y) ∈ B
    rw [he,add_sub_cancel_left]; exact k hz)

theorem include_ker (c : Projection A D X) (b : Projection B N Y) (h : D ≤ N) (k : A ≤ B)
    (x : X) : includeMap c b h k x = 0 ↔ c.rep x ∈ B := b.kernel _

theorem twice_mono (h : D ≤ N) : twice D ≤ twice N := by
  intro x hx
  obtain ⟨u,hu,he⟩ := mem_twice.mp hx
  exact mem_twice.mpr ⟨u,h hu,he⟩

theorem include_kernel_bound [Finite G] (p : Projection D N G)
    (c : Projection (twice D) D X) (b : Projection (twice N) N Y) :
    Nat.card (includeMap c b p.sub (twice_mono p.sub)).ker ≤ Nat.card (twoPart G) := by
  let f := includeMap c b p.sub (twice_mono p.sub)
  have he (a : f.ker) : ∃ v : N, c.rep a.val = v.val + v.val := by
    obtain ⟨v,hv,hh⟩ := mem_twice.mp ((include_ker c b _ _ a.val).mp a.property)
    exact ⟨⟨v,hv⟩,hh⟩
  choose v hv using he
  have ha (a : f.ker) : p.π (v a) ∈ twoPart G := by
    change p.π (v a) + p.π (v a) = 0
    rw [← map_add,p.kernel]
    change (v a).val + (v a).val ∈ D
    rw [← hv]
    exact c.rep_mem _
  let φ : f.ker → twoPart G := fun a => ⟨p.π (v a),ha a⟩
  apply Nat.card_le_card_of_injective φ
  intro a a' hh
  have hd := p.same.mp (show p.π (v a) = p.π (v a') from congrArg (fun a : twoPart G => a.val) hh)
  apply Subtype.ext
  apply (c.rep_sub _ _).mp
  exact mem_twice.mpr ⟨_,hd,by rw [hv,hv]; abel⟩

end
end Leech24.Intermediate
