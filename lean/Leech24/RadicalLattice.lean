import Leech24.Torsion
import Leech24.Covolume

/-!
# The radical lattice and its volume

We prove Γ is a full discrete module and [Γ:D] = |radical| from
the lifts alone. The ambient N is used only to obtain discreteness.
-/
namespace Leech24
noncomputable section
open scoped RealInnerProductSpace
open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] {D N : Submodule ℤ V}
variable {Y : Type*}

theorem relIndex_of_reps (D N : Submodule ℤ V) (f : Y → V)
    (hmem : ∀ y, f y ∈ N)
    (hfull : ∀ v ∈ N, ∃ y, v - f y ∈ D)
    (huniq : ∀ x y, f x - f y ∈ D → x = y) :
    D.toAddSubgroup.relIndex N.toAddSubgroup = Nat.card Y := by
  let H := D.toAddSubgroup.addSubgroupOf N.toAddSubgroup
  let lift (y : Y) : N.toAddSubgroup := ⟨f y, hmem y⟩
  let qf : Y → (N.toAddSubgroup ⧸ H) := fun y => (lift y : N.toAddSubgroup ⧸ H)
  have hb : Function.Bijective qf := by
    constructor
    · intro x y he
      have h : -f x + f y ∈ D := QuotientAddGroup.eq.mp he
      exact (huniq y x (by simpa only [sub_eq_neg_add] using h)).symm
    · intro q
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨y, hy⟩ := hfull v v.property
      refine ⟨y, QuotientAddGroup.eq.mpr ?_⟩
      change -f y + v.val ∈ D
      rw [← sub_eq_neg_add]
      exact hy
  exact (Nat.card_congr (Equiv.ofBijective qf hb)).symm

variable [InnerProductSpace ℝ V] {G X : Type*} [AddCommGroup G] [AddCommGroup X]
variable {T : TwoLifts D G} {R : Representatives T X}

namespace TwoLifts

def Faithful (T : TwoLifts D G) := ∀ b c, T.rep b - T.rep c ∈ D → b = c

theorem gamma_add (T : TwoLifts D G) (he : EvenSq (D : Set V)) {x y : V}
    (hx : x ∈ T.gamma) (hy : y ∈ T.gamma) : x + y ∈ T.gamma := by
  obtain ⟨b, hb, u, hu, rfl⟩ := hx
  obtain ⟨c, hc, v, hv, rfl⟩ := hy
  obtain ⟨z, hz, hadd⟩ := T.add b c
  refine ⟨b + c, fun a => ?_, u + v - z, D.sub_mem (D.add_mem hu hv) hz, ?_⟩
  · have h : integral (2 * ⟪z, T.rep a⟫) := by
      rw [two_mul, ← inner_add_right]
      exact he.self_dual_subset hz _ (T.dbl a)
    rw [hadd, inner_add_left, inner_add_left, mul_add, mul_add]
    exact ((hb a).add (hc a)).add h
  · rw [hadd]
    abel

theorem gamma_neg (T : TwoLifts D G) {x : V} (hx : x ∈ T.gamma) : -x ∈ T.gamma := by
  obtain ⟨b, hb, u, hu, rfl⟩ := hx
  exact ⟨b, hb, -(T.rep b + T.rep b) - u, D.sub_mem (D.neg_mem (T.dbl b)) hu, by abel⟩

def gammaGroup (T : TwoLifts D G) (he : EvenSq (D : Set V)) : AddSubgroup V where
  carrier := T.gamma
  zero_mem' := T.base_subset he D.zero_mem
  add_mem' := T.gamma_add he
  neg_mem' := T.gamma_neg

def gammaLattice (T : TwoLifts D G) (he : EvenSq (D : Set V)) : Submodule ℤ V :=
  (T.gammaGroup he).toIntSubmodule

theorem gamma_le (T : TwoLifts D G) (he : EvenSq (D : Set V)) (hsub : D ≤ N)
    (hmem : ∀ c, T.rep c ∈ N) : T.gammaLattice he ≤ N := by
  intro x hx
  obtain ⟨b, _, u, hu, rfl⟩ := (show x ∈ T.gamma from hx)
  exact N.add_mem (hmem _) (hsub hu)

variable [Fintype G]

@[simp] theorem mem_radical (T : TwoLifts D G) (b : G) :
    b ∈ T.radical ↔ ∀ c, integral (2 * ⟪T.rep b, T.rep c⟫) := by
  classical
  simp [radical]

theorem gamma_index (he : EvenSq (D : Set V)) (hf : T.Faithful) :
    D.toAddSubgroup.relIndex (T.gammaLattice he).toAddSubgroup = T.radical.card := by
  have hc : Nat.card (↥T.radical) = T.radical.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← hc]
  refine relIndex_of_reps _ _ (fun b : T.radical => T.rep b.val) ?_ ?_ ?_
  · intro b
    exact ⟨b.val, (T.mem_radical _).mp b.property, 0, D.zero_mem, (add_zero _).symm⟩
  · intro v hv
    obtain ⟨b, hb, z, hz, rfl⟩ := (show v ∈ T.gamma from hv)
    exact ⟨⟨b, (T.mem_radical _).mpr hb⟩, by simpa only [add_sub_cancel_left] using hz⟩
  · exact fun x y h => Subtype.ext (hf _ _ h)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [DiscreteTopology D] [IsZLattice ℝ D] [DiscreteTopology N]

theorem gamma_volume (he : EvenSq (D : Set V)) (hf : T.Faithful)
    (hsub : D ≤ N) (hmem : ∀ c, T.rep c ∈ N) (hD : ZLattice.covolume D = 2)
    {ℓ : ℕ} (hℓ : T.radical.card = 2 ^ ℓ) {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    ∃ B : Gaussian.Change ι, (Coordinates.ofONB b).Enumerates B T.gamma ∧
      Gaussian.volumeFactor B = 2 / (2 : ℝ) ^ ℓ := by
  let H := T.gammaLattice he
  have hd : D ≤ H := T.base_subset he
  obtain ⟨ht, hl⟩ := lattice_between H hd (T.gamma_le he hsub hmem)
  letI : DiscreteTopology H := ht
  letI : IsZLattice ℝ H := hl
  obtain ⟨B, hb, hv⟩ := Coordinates.matrix_of_lattice b H
  refine ⟨B, hb, hv.trans ?_⟩
  have hi := ZLattice.covolume_div_covolume_eq_relIndex' D H hd
  rw [hD, show D.toAddSubgroup.relIndex H.toAddSubgroup = _ from gamma_index he hf,
    hℓ, Nat.cast_pow, Nat.cast_ofNat] at hi
  rw [eq_div_iff (by positivity)]
  rw [mul_comm]
  exact ((div_eq_iff (ZLattice.covolume_pos H).ne').mp hi).symm

end TwoLifts

omit [InnerProductSpace ℝ V] in
theorem Representatives.Transversal.index (p : R.Transversal N) :
    D.toAddSubgroup.relIndex N.toAddSubgroup = Nat.card X := by
  refine relIndex_of_reps _ _ R.rep p.mem ?_ p.unique
  intro x hx
  obtain ⟨y, z, hz, rfl⟩ := p.full x hx
  exact ⟨y, by simpa only [add_sub_cancel_left] using hz⟩

end
end Leech24
