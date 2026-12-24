import Leech24.VolumeChange

/-!
# An index-two extension of a rectangular lattice for the endpoint 16/3
-/
namespace Leech24.TripleTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Real
variable {x y : Space} {j : Ax} {z : ZVec}

def d (i : Ax) := if i.val < 3 then 2/√3 else (2:ℝ)

theorem d_pos (i : Ax) : 0 < d i := by unfold d;split <;> positivity

theorem d_sq (i : Ax) : d i ^ 2 = if i.val < 3 then 4/3 else (4:ℝ) := by
  unfold d
  split <;> norm_num [div_pow,Real.sq_sqrt]

def place : ZVec →+ Space where
  toFun z := WithLp.toLp 2 fun i => d i * (z i:ℝ)
  map_zero' := by ext i;simp
  map_add' := by intro u v;ext i;simp [mul_add]

theorem place_apply (z : ZVec) (i : Ax) : place z i = d i * (z i:ℝ) := rfl

theorem place_inj : Function.Injective place := by
  intro a b h
  funext i
  have hh := congrArg (fun x : Space => x i) h
  exact_mod_cast mul_left_cancel₀ (d_pos i).ne'
    (show d i * (a i:ℝ) = d i * (b i:ℝ) from hh)

def same (z : ZVec) : Prop := ∀ i : Ax, i.val < 3 → 2 ∣ z i - z 0

def lattice : Submodule ℤ Space := AddSubgroup.toIntSubmodule {
  carrier := {x | ∃ z, same z ∧ place z = x}
  zero_mem' := ⟨0,by simp [same],map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u+v,fun i hi => ?_,map_add _ _ _⟩
    simp only [Pi.add_apply]
    have := hu i hi
    have := hv i hi
    omega
  neg_mem' := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨-u,fun i hi => ?_,map_neg _ _⟩
    simp only [Pi.neg_apply]
    have := hu i hi
    omega }

def seed : ZVec := unitZ 0 + unitZ 1 + unitZ 2
def glue := place seed

def rectangular (z : ZVec) := ∀ i : Ax, i.val < 3 → 2 ∣ z i

theorem seed_apply (hi : j.val < 3) : seed j = 1 := by
  exact (show ∀ k : Ax, k.val < 3 → seed k = 1 by decide +kernel) j hi

theorem membership : x ∈ lattice ↔ ∃ z, same z ∧ place z = x := Iff.rfl

theorem two_cosets (x : Space) :
    x ∈ lattice ↔ ∃ z, rectangular z ∧ (x = place z ∨ x = glue + place z) := by
  rw [membership]
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_cases hh : 2 ∣ z 0
    · refine ⟨z,fun i hi => ?_,Or.inl rfl⟩
      have := hz i hi
      omega
    refine ⟨z-seed,fun i hi => ?_,Or.inr ?_⟩
    · rw [Pi.sub_apply,seed_apply hi]
      have := hz i hi
      omega
    rw [glue,← map_add,add_comm,sub_add_cancel]
  rintro ⟨z,hz,rfl|rfl⟩
  · exact ⟨z,fun i hi => dvd_sub (hz i hi) (hz 0 (by decide)),rfl⟩
  refine ⟨seed+z,fun i hi => ?_,map_add _ _ _⟩
  simp only [Pi.add_apply,seed_apply hi,seed_apply (j := 0) (by decide)]
  have := hz i hi
  have := hz 0 (by decide)
  omega

theorem glue_mem : glue ∈ lattice := by
  refine ⟨seed,fun i hi => ?_,rfl⟩
  rw [seed_apply hi,seed_apply (j := 0) (by decide),sub_self]
  exact dvd_zero _

theorem twice_unit (i : Ax) : place (unitZ i) + place (unitZ i) ∈ lattice := by
  refine ⟨unitZ i+unitZ i,fun j _ => ?_,map_add _ _ _⟩
  simp only [Pi.add_apply]
  omega

end
end Leech24.TripleTest
