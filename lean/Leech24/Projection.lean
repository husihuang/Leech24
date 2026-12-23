import Leech24.RadicalLattice
import Leech24.RadicalParity
import Mathlib.GroupTheory.PGroup

/-!
# Lifts from a genuine quotient

An abstract additive projection with the specified kernel suffices.
The canonical projection to the actual quotient is an instance.
The choice function need not preserve addition or zero.
-/

namespace Leech24
noncomputable section

variable {X : Type*} [AddCommGroup X]

def twoPart (X : Type*) [AddCommGroup X] : AddSubgroup X where
  carrier := {x | x + x = 0}
  zero_mem' := add_zero _
  add_mem' := by
    intro x y hx hy
    change x + y + (x + y) = 0
    rw [add_add_add_comm, show x + x = 0 from hx, show y + y = 0 from hy, zero_add]
  neg_mem' := by
    intro x hx
    change -x + -x = 0
    rw [← neg_add, show x + x = 0 from hx, neg_zero]

theorem twoPart.exp (b : twoPart X) : b + b = 0 := Subtype.ext b.property

theorem elementary_card [Finite X] (h : ∀ b : X, b + b = 0) :
    ∃ d : ℕ, Nat.card X = 2 ^ d := by
  have ht : IsPGroup 2 (Multiplicative X) := by
    intro x
    refine ⟨1, ?_⟩
    rw [pow_one, sq]
    exact congrArg Multiplicative.ofAdd (h x.toAdd)
  obtain ⟨d, hd⟩ := ht.exists_card_eq
  exact ⟨d, (Nat.card_congr (Multiplicative.ofAdd : X ≃ Multiplicative X)).trans hd⟩

variable {V : Type*} [NormedAddCommGroup V] {D N : Submodule ℤ V}

structure Projection (D N : Submodule ℤ V) (X : Type*) [AddCommGroup X] where
  sub : D ≤ N
  π : N →+ X
  onto : Function.Surjective π
  kernel : ∀ v : N, π v = 0 ↔ v.val ∈ D

namespace Projection

abbrev Quot (D N : Submodule ℤ V) :=
  N.toAddSubgroup ⧸ D.toAddSubgroup.addSubgroupOf N.toAddSubgroup

def canonical (h : D ≤ N) : Projection D N (Quot D N) where
  sub := h
  π := QuotientAddGroup.mk' (D.toAddSubgroup.addSubgroupOf N.toAddSubgroup)
  onto := QuotientAddGroup.mk_surjective
  kernel _ := QuotientAddGroup.eq_zero_iff _

variable (p : Projection D N X)

def sectionMap (x : X) : N := (p.onto x).choose

@[simp] theorem project_section (x : X) : p.π (p.sectionMap x) = x :=
  (p.onto x).choose_spec

def rep (x : X) : V := (p.sectionMap x).val

theorem rep_mem (x : X) : p.rep x ∈ N := (p.sectionMap x).property

theorem same {v w : N} : p.π v = p.π w ↔ v.val - w.val ∈ D := by
  rw [← sub_eq_zero, ← map_sub, p.kernel]
  rfl

theorem rep_sub (x y : X) : p.rep x - p.rep y ∈ D ↔ x = y := by
  rw [rep, rep, ← p.same, p.project_section, p.project_section]

theorem rep_add (x y : X) : ∃ z ∈ D, p.rep (x + y) = p.rep x + p.rep y + z := by
  have h : p.π (p.sectionMap (x + y)) = p.π (p.sectionMap x + p.sectionMap y) := by
    rw [map_add, p.project_section, p.project_section, p.project_section]
  exact ⟨_, p.same.mp h, by simp [rep]⟩

def lifts : TwoLifts D (twoPart X) where
  rep b := p.rep b.val
  dbl b := (p.kernel (p.sectionMap b.val + p.sectionMap b.val)).mp (by
    rw [map_add, p.project_section]; exact b.property)
  add b c := p.rep_add _ _

theorem faithful : p.lifts.Faithful :=
  fun _ _ h => Subtype.ext ((p.rep_sub _ _).mp h)

theorem lifts_mem (b : twoPart X) : p.lifts.rep b ∈ N := p.rep_mem _

def reps : Representatives p.lifts X where
  rep := p.rep
  inc := Subtype.val
  compat c x := by
    obtain ⟨z, hz, h⟩ := p.rep_add x c.val
    exact ⟨z, hz, h.trans (add_assoc _ _ _)⟩

theorem transversal : p.reps.Transversal N where
  mem := p.rep_mem
  sub := p.sub
  unique x y := (p.rep_sub x y).mp
  add := p.rep_add
  full v hv := by
    let u : N := ⟨v, hv⟩
    have h : p.π u = p.π (p.sectionMap (p.π u)) := (p.project_section _).symm
    exact ⟨p.π u, _, p.same.mp h, (by change v = p.rep (p.π u) + (v - p.rep (p.π u)); abel)⟩

include p in
theorem index : D.toAddSubgroup.relIndex N.toAddSubgroup = Nat.card X :=
  p.transversal.index

theorem finite_quotient [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [DiscreteTopology D] [IsZLattice ℝ D]
    [DiscreteTopology N] [IsZLattice ℝ N] (h : D ≤ N) : Finite (Quot D N) := by
  have he := ZLattice.covolume_div_covolume_eq_relIndex' D N h
  have hp := div_pos (ZLattice.covolume_pos D) (ZLattice.covolume_pos N)
  rw [he] at hp
  have hh : 0 < Nat.card (Quot D N) := by
    change 0 < D.toAddSubgroup.relIndex N.toAddSubgroup
    exact_mod_cast hp
  exact Nat.finite_of_card_ne_zero hh.ne'

end Projection
end
end Leech24
