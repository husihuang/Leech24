import Leech24.PhaseGenerators
import Leech24.VolumeChange

/-!
# Exactly 48 cosets over the even integral grid
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

theorem digit {m : ℕ} [NeZero m] (x y : ZMod m)
    (hi : integral (((x.val:ℝ)-y.val)/m)) : x = y := by
  obtain ⟨k,hk⟩ := hi
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [div_eq_iff hn,mul_comm] at hk
  have hv : (x.val:ℤ)-y.val = (m:ℤ)*k := by exact_mod_cast hk
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x.val:ℤ)-y.val) m).mpr ⟨k,hv⟩
  simpa [sub_eq_zero] using hh

theorem separate (x y : X) (he : rep x - rep y ∈ intGrid) : x = y := by
  obtain ⟨z,hz⟩ := (intGrid_mem _).mp he
  have hi (i : Ax) : integral (rep x i - rep y i) :=
    ⟨z i,congrArg (fun t : Space => t i) hz⟩
  refine Prod.ext (digit _ _ ?_) (Prod.ext (digit _ _ ?_)
    (Prod.ext (digit _ _ ?_) (digit _ _ ?_)))
  · have hh := hi 0
    simp (config := {decide := true}) [rep,a,b,c,d,basis_at] at hh ⊢
    convert hh using 1
    ring
  · have hh := hi 2
    simp (config := {decide := true}) [rep,a,b,c,d,basis_at] at hh ⊢
    convert hh using 1
    ring
  · have hh := hi 4
    simp (config := {decide := true}) [rep,a,b,c,d,basis_at] at hh ⊢
    convert hh using 1
    ring
  · have hh := hi 5
    simp (config := {decide := true}) [rep,a,b,c,d,basis_at] at hh ⊢
    convert hh using 1
    ring

def group : AddSubgroup Space where
  carrier := {v | ∃ x, v-rep x ∈ grid}
  zero_mem' := ⟨0,by simp [rep_zero]⟩
  add_mem' := by
    rintro v w ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨z,hz,he⟩ := rep_add x y
    refine ⟨x+y,?_⟩
    rw [he,show v+w-(rep x+rep y+z) = (v-rep x)+(w-rep y)-z by abel]
    exact grid.sub_mem (grid.add_mem hx hy) hz
  neg_mem' := by
    rintro v ⟨x,hx⟩
    obtain ⟨z,hz,he⟩ := rep_add x (-x)
    rw [add_neg_cancel,rep_zero] at he
    refine ⟨-x,?_⟩
    rw [show -v-rep (-x) = z-(v-rep x) by
      calc
        _ = -v-rep (-x)+(rep x+rep (-x)+z) := by rw [← he,add_zero]
        _ = _ := by abel]
    exact grid.sub_mem hz hx

def lattice := group.toIntSubmodule

theorem mem {v : Space} : v ∈ lattice ↔ ∃ x, v-rep x ∈ grid := Iff.rfl

theorem grid_le : grid ≤ lattice := fun x hx => mem.mpr ⟨0,by simpa [rep_zero]⟩

theorem in_lattice (x : X) : rep x ∈ lattice := mem.mpr ⟨x,by simp⟩

theorem full (v : Space) (hv : v ∈ lattice) : ∃ x z, z ∈ grid ∧ v = rep x + z := by
  obtain ⟨x,hx⟩ := mem.mp hv
  exact ⟨x,_,hx,by abel⟩

theorem exact_grid (u : Space) (hu : u ∈ lattice) (hi : u ∈ intGrid) : u ∈ grid := by
  obtain ⟨x,z,hz,rfl⟩ := full u hu
  have hx : x = 0 := separate _ _ (by
    rw [rep_zero,sub_zero]
    simpa using intGrid.sub_mem hi (grid_sub_int hz))
  rw [hx,rep_zero,zero_add]
  exact hz

end
end Leech24.PhaseTest
