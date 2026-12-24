import Leech24.PhaseCosets

/-!
# The quotient and the full lattice for the phase test
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

theorem in_subgroup {L : Submodule ℤ Space} (x : Space) (hx : x ∈ L) (n : ℕ) :
    (n:ℝ) • x ∈ L := by
  rw [Nat.cast_smul_eq_nsmul]
  exact L.nsmul_mem hx n

theorem generators (L : Submodule ℤ Space) :
    lattice ≤ L ↔ grid ≤ L ∧ a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ d ∈ L := by
  constructor
  · intro h
    refine ⟨grid_le.trans h,?_,?_,?_,?_⟩
    · simpa only [rep,ZMod.val_zero,ZMod.val_one,Nat.cast_one,Nat.cast_zero,one_smul,
        zero_smul,add_zero,zero_add] using h (in_lattice (1,0,0,0))
    · simpa only [rep,ZMod.val_zero,ZMod.val_one,Nat.cast_one,Nat.cast_zero,one_smul,
        zero_smul,add_zero,zero_add] using h (in_lattice (0,1,0,0))
    · simpa only [rep,ZMod.val_zero,ZMod.val_one,Nat.cast_one,Nat.cast_zero,one_smul,
        zero_smul,add_zero,zero_add,show (1:ZMod 4).val = 1 by decide] using h (in_lattice (0,0,1,0))
    · simpa only [rep,ZMod.val_zero,ZMod.val_one,Nat.cast_one,Nat.cast_zero,one_smul,
        zero_smul,add_zero,zero_add] using h (in_lattice (0,0,0,1))
  rintro ⟨hg,ha,hb,hc,hd⟩ v hv
  obtain ⟨x,z,hz,rfl⟩ := full v hv
  exact L.add_mem (L.add_mem (L.add_mem (L.add_mem (in_subgroup a ha x.1.val)
    (in_subgroup b hb x.2.1.val)) (in_subgroup c hc x.2.2.1.val))
    (in_subgroup d hd x.2.2.2.val)) (hg hz)

def read (v : lattice) := (mem.mp v.property).choose

theorem read_mem (v : lattice) : (v:Space) - rep (read v) ∈ grid :=
  (mem.mp v.property).choose_spec

theorem read_eq (v : lattice) (x : X) (hx : (v:Space)-rep x ∈ grid) : read v = x := by
  apply separate
  apply grid_sub_int
  rw [show rep (read v)-rep x = ((v:Space)-rep x)-((v:Space)-rep (read v)) by abel]
  exact grid.sub_mem hx (read_mem v)

def projection : Projection grid lattice X where
  sub := grid_le
  π := {
    toFun := read
    map_zero' := read_eq 0 0 (by simp [rep_zero])
    map_add' := by
      intro v u
      apply read_eq
      obtain ⟨z,hz,he⟩ := rep_add (read v) (read u)
      change (v:Space) + (u:Space) - rep (read v + read u) ∈ grid
      rw [he,show (v:Space) + u - (rep (read v) + rep (read u) + z) =
        ((v:Space)-rep (read v)) + ((u:Space)-rep (read u)) - z by abel]
      exact grid.sub_mem (grid.add_mem (read_mem v) (read_mem u)) hz }
  onto x := ⟨⟨rep x,in_lattice _⟩,read_eq _ _ (by simp)⟩
  kernel v := by
    change read v = 0 ↔ _
    constructor
    · intro h
      simpa [h,rep_zero] using read_mem v
    exact fun h => read_eq v 0 (by simpa [rep_zero])

theorem twelve (v : lattice) : (12:ℝ) • (v:Space) ∈ grid := by
  have hh : ∀ x : X, (12:ℕ) • x = 0 := by decide +kernel
  have ht := (projection.kernel ((12:ℕ) • v)).mp (by rw [map_nsmul,hh])
  change (12:ℕ) • (v:Space) ∈ grid at ht
  simpa only [← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_ofNat] using ht

instance : DiscreteTopology lattice := by
  apply discrete_of_min lattice (show 0 < (2:ℝ)/144 by norm_num)
  intro v hv hn
  have hi := grid_min _ (twelve ⟨v,hv⟩) (smul_ne_zero (by norm_num) hn)
  rw [q_smul] at hi
  linarith only [hi]

instance : IsZLattice ℝ lattice where
  span_top := top_unique (by
    rw [← IsZLattice.span_top (K := ℝ) (L := grid)]
    exact Submodule.span_mono grid_le)

end
end Leech24.PhaseTest
