import Leech24.Projection
import Leech24.Parity
import Mathlib.Data.ZMod.Basic

/-!
# The quotient L / 2L

We construct the reduction map from a ℤ-basis. Surjectivity and
identification of its kernel lead to the index formula for every
intermediate lattice. The coordinates can also be used for counting
short binary labels.
-/
namespace Leech24
noncomputable section
open Module

variable {V : Type*} [NormedAddCommGroup V] {L E : Submodule ℤ V}
variable {v w : V}

def twice (L : Submodule ℤ V) : Submodule ℤ V :=
  L.map ((2 : ℤ) • LinearMap.id)

theorem mem_twice : v ∈ twice L ↔ ∃ z ∈ L, v = z + z := by
  simp only [twice, Submodule.mem_map, LinearMap.add_apply, LinearMap.id_apply, two_smul, eq_comm]

theorem twice_le (L : Submodule ℤ V) : twice L ≤ L := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_twice.mp hx
  exact L.add_mem hz hz

theorem same_iff : SameClass L v w ↔ v - w ∈ twice L := mem_twice.symm

theorem same_zero : SameClass L v 0 ↔ v ∈ twice L := by rw [same_iff, sub_zero]

theorem parity_iff (hv : v ∈ L) : w ∈ paritySet L v ↔ w - v ∈ twice L := by
  constructor
  · intro h
    exact same_iff.mp h.2.symm
  · intro h
    have hh := L.add_mem (twice_le L h) hv
    rw [sub_add_cancel] at hh
    exact ⟨hh, (same_iff.mpr h).symm⟩

def translateClass (hv : v ∈ L) : twice L ≃ paritySet L v where
  toFun z := ⟨z.val + v, (parity_iff hv).mpr (by rw [add_sub_cancel_right]; exact z.property)⟩
  invFun x := ⟨x.val - v, (parity_iff hv).mp x.property⟩
  left_inv _ := Subtype.ext (add_sub_cancel_right _ _)
  right_inv _ := Subtype.ext (sub_add_cancel _ _)

variable {ι : Type*} [Fintype ι]

def reduction (b : Basis ι ℤ L) : L →+ (ι → ZMod 2) where
  toFun x i := (b.equivFun x i : ZMod 2)
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

theorem reduction_surj (b : Basis ι ℤ L) : Function.Surjective (reduction b) := by
  intro v
  refine ⟨b.equivFun.symm (fun i => ((v i).val : ℤ)), ?_⟩
  funext i
  change (b.equivFun (b.equivFun.symm _) i : ZMod 2) = _
  rw [b.equivFun.apply_symm_apply, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem reduction_kernel (b : Basis ι ℤ L) (v : L) :
    reduction b v = 0 ↔ v.val ∈ twice L := by
  rw [mem_twice]
  constructor
  · intro hv
    have hh (i : ι) : ∃ z : ℤ, b.equivFun v i = 2 * z := by
      have ht : (b.equivFun v i : ZMod 2) = 0 := congrFun hv i
      simpa only [Nat.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht
    choose z hz using hh
    let u := b.equivFun.symm z
    have h : v = u + u := by
      apply b.equivFun.injective
      rw [map_add, show b.equivFun u = z from b.equivFun.apply_symm_apply _]
      funext i
      rw [hz, two_mul, Pi.add_apply]
    exact ⟨u.val, u.property, congrArg Subtype.val h⟩
  · rintro ⟨x, hx, he⟩
    let u : L := ⟨x, hx⟩
    have ht : v = u + u := Subtype.ext he
    rw [ht, map_add]
    funext i
    rw [Pi.add_apply, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul, Pi.zero_apply]

def modTwo (b : Basis ι ℤ L) : Projection (twice L) L (ι → ZMod 2) where
  sub := twice_le L
  π := reduction b
  onto := reduction_surj b
  kernel := reduction_kernel b

theorem twice_index_basis (b : Basis ι ℤ L) :
    (twice L).toAddSubgroup.relIndex L.toAddSubgroup = 2 ^ Fintype.card ι := by
  classical
  rw [(modTwo b).index, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

theorem twice_index (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    (twice L).toAddSubgroup.relIndex L.toAddSubgroup = 2 ^ finrank ℝ V := by
  rw [← ZLattice.rank ℝ L, finrank_eq_card_chooseBasisIndex]
  exact twice_index_basis (Module.Free.chooseBasis ℤ L)

theorem intermediate_index (h₁ : twice L ≤ E) (h₂ : E ≤ L) {j : ℕ}
    (hj : E.toAddSubgroup.relIndex L.toAddSubgroup = 2 ^ j) (hle : j ≤ finrank ℝ V) :
    (twice L).toAddSubgroup.relIndex E.toAddSubgroup = 2 ^ (finrank ℝ V - j) := by
  have h := AddSubgroup.relIndex_mul_relIndex _ _ _
    (show (twice L).toAddSubgroup ≤ E.toAddSubgroup from h₁)
    (show E.toAddSubgroup ≤ L.toAddSubgroup from h₂)
  rw [twice_index, hj] at h
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ j)
  rw [h, ← pow_add, Nat.sub_add_cancel hle]

end
end Leech24
