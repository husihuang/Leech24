import Leech24.EdgePriority

/-!
# A shortest line chosen with priority for Delaunay edges
-/
namespace Leech24.Selection
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Tiling Tiling.Near
variable {L E : Submodule ℤ Space} {v w x y : Space} {i j : Node}

def preferred (L : Submodule ℤ Space) (S : Set Space) : Space :=
  if e : ∃ x ∈ S, isEdge L x then e.choose
  else if m : ∃ x ∈ S, ∀ y ∈ S, q x ≤ q y then m.choose else 0

def pick (L : Submodule ℤ Space) (x : Space) := preferred L (paritySet L x)

def mark (L : Submodule ℤ Space) (x : Space) : ℝ :=
  if SameClass L x 0 then 0 else if x = pick L x ∨ x = -pick L x then 1 else 0

theorem pick_eq (hx : SameClass L v x) : pick L v = pick L x := by
  have he : paritySet L v = paritySet L x := by
    ext u
    exact ⟨fun h => ⟨h.1,hx.symm.trans h.2⟩,fun h => ⟨h.1,hx.trans h.2⟩⟩
  rw [pick,he,pick]

theorem mark_zero (hv : SameClass L v 0) : mark L v = 0 := if_pos hv

@[simp] theorem zero (L : Submodule ℤ Space) : mark L 0 = 0 := mark_zero (SameClass.refl 0)

theorem mark_cases (L : Submodule ℤ Space) (x : Space) : mark L x = 0 ∨ mark L x = 1 := by
  unfold mark; split_ifs <;> simp

theorem mark_nonneg (L : Submodule ℤ Space) (x : Space) : 0 ≤ mark L x := by
  rcases mark_cases L x with h|h <;> simp [h]

theorem mark_pair (hx : SameClass L v x) (hv : ¬SameClass L v 0) :
    mark L x = if x = pick L v ∨ x = -pick L v then 1 else 0 := by
  rw [mark,if_neg (fun h => hv (hx.trans h)),pick_eq hx]

theorem of_edge (h : isEdge L x) (hx : x ∈ L) : mark L x = 1 := by
  have hn : ¬ SameClass L x 0 := by
    intro he
    have hu := h.minimal ⟨L.zero_mem,he⟩
    rw [q_zero] at hu
    exact (q_pos h.1).not_ge hu
  have g : ∃ v ∈ paritySet L x, isEdge L v := ⟨x,⟨hx,SameClass.refl x⟩,h⟩
  rw [mark,if_neg hn,pick,preferred,dif_pos g,
    if_pos (h.same g.choose_spec.2 g.choose_spec.1.2)]

variable [DiscreteTopology L]

theorem pick_min (hx : x ∈ L) :
    pick L x ∈ paritySet L x ∧ ∀ y ∈ paritySet L x, q (pick L x) ≤ q y := by
  have hm := (class_finite (L := L) x).exists_min ⟨x,hx,SameClass.refl x⟩
  unfold pick preferred
  split
  next h =>
    obtain ⟨ha,hb⟩ := h.choose_spec
    exact ⟨ha,fun y hy => hb.minimal ⟨hy.1,ha.2.symm.trans hy.2⟩⟩
  exact hm.choose_spec

theorem short (hm : MinSq (L : Set Space) 4) (hx : x ∈ L) (hn : x ≠ 0)
    (h : q x < 8) : mark L x = 1 := by
  have hz : ¬SameClass L x 0 := fun hg => by linarith [zero_class_bound hm hg hn]
  obtain ⟨ha,hb⟩ := pick_min hx
  have hh := hb x ⟨hx,SameClass.refl x⟩
  exact (mark_pair (SameClass.refl _) hz).trans
    (if_pos (short_unique hm ha.1 ha.2 h (hh.trans h.le)))

theorem minimum (hx : x ∈ L) (h : mark L x ≠ 0) (hv : v ∈ paritySet L x) : q x ≤ q v := by
  have hn : ¬SameClass L x 0 := fun he => h (mark_zero he)
  rw [mark_pair (SameClass.refl _) hn] at h
  have hh := (pick_min hx).2 v hv
  rcases of_not_not (fun he => h (if_neg he)) with he|he
  · exact (congrArg q he).trans_le hh
  · exact (congrArg q he).trans_le (by rwa [q_neg])

theorem upper (hc : CoversSq (L : Set Space) 2.000001) (hx : x ∈ L)
    (h : mark L x ≠ 0) : q x ≤ 8.000004 := by
  obtain ⟨v,hv,hq⟩ := parity_covers hc hx 0
  rw [zero_sub,q_neg] at hq
  linarith only [hq,minimum hx h hv]

end
end Leech24.Selection
