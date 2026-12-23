import Leech24.Coordinates
import Leech24.Projection
import Mathlib.Data.ZMod.Basic

/-!
# The even-sum grid and the exact parity of every integral translation
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



abbrev Ax := Fin 24
abbrev Space := EuclideanSpace ℝ Ax
abbrev ZVec := Ax → ℤ
abbrev Word := Ax → ZMod 2

def tot : ZVec →+ ℤ where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

theorem tot_eq (z : ZVec) : tot z = ∑ i, z i := rfl

def iv : ZVec →+ Space where
  toFun v := WithLp.toLp 2 (fun i => (v i : ℝ))
  map_zero' := by ext i; simp
  map_add' v w := by ext i; simp

@[simp] theorem iv_at (v : ZVec) (i : Ax) : iv v i = (v i : ℝ) := rfl

theorem iv_injective : Function.Injective iv := by
  intro x y h
  ext i
  have he := congrArg (fun v : Space => v i) h
  simpa using he

def dot (x y : ZVec) := ∑ i, x i * y i
def normNum (x : ZVec) := dot x x

theorem iv_inner (x y : ZVec) : ⟪iv x,iv y⟫ = (dot x y : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  simp [dotProduct,dot]

theorem iv_norm (x : ZVec) : q (iv x) = (normNum x : ℝ) := by
  rw [normNum,← iv_inner x x,real_inner_self_eq_norm_sq]
  rfl

def grid : Submodule ℤ Space where
  carrier := {x | ∃ z : ZVec, x = iv z ∧ 2 ∣ tot z}
  zero_mem' := ⟨0, (map_zero iv).symm, by simp⟩
  add_mem' := by
    rintro x y ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩
    exact ⟨v+w,(map_add iv _ _).symm,by rw [map_add]; exact dvd_add hv hw⟩
  smul_mem' := by
    rintro n x ⟨v,rfl,hv⟩
    refine ⟨n • v,(map_zsmul iv _ _).symm,?_⟩
    rw [map_zsmul,smul_eq_mul]
    exact dvd_mul_of_dvd_right hv n

theorem grid_iff {x : Space} : x ∈ grid ↔ ∃ z, x = iv z ∧ 2 ∣ tot z := Iff.rfl

@[simp] theorem iv_grid (z : ZVec) : iv z ∈ grid ↔ 2 ∣ tot z := by
  rw [grid_iff]
  exact ⟨by rintro ⟨v,h,hv⟩; rw [iv_injective h]; exact hv,fun h => ⟨z,rfl,h⟩⟩

theorem double_grid (z : ZVec) : iv z + iv z ∈ grid := by
  rw [← map_add,iv_grid,map_add]
  omega

def ExactGrid (N : Submodule ℤ Space) := ∀ z, iv z ∈ N ↔ 2 ∣ tot z

variable {N : Submodule ℤ Space} {x y : Space}

theorem ExactGrid.sub (hN : ExactGrid N) : grid ≤ N := by
  rintro _ ⟨z,rfl,hz⟩
  exact (hN z).mpr hz

theorem ExactGrid.translate (hN : ExactGrid N) (hx : x ∈ N) (z : ZVec) :
    x + iv z ∈ N ↔ 2 ∣ tot z := by
  rw [← hN]
  exact ⟨fun h => by simpa using N.sub_mem h hx, N.add_mem hx⟩

theorem ExactGrid.competing (hN : ExactGrid N) (v : Space) {z w : ZVec} (hz : v + iv z ∈ N) :
    v + iv w ∈ N ↔ 2 ∣ tot w - tot z := by
  have he := hN.translate hz (w-z)
  rw [map_sub,map_sub,add_assoc,add_sub_cancel] at he
  exact he

theorem ExactGrid.torus (hN : ExactGrid N) (hx : x ∈ N) (hy : y ∈ N) :
    x-y ∈ grid ↔ ∃ z, x-y = iv z := by
  constructor
  · rintro ⟨z,hz,_⟩; exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,hz,(hN z).mp (hz ▸ N.sub_mem hx hy)⟩

end
end Leech24.Frame
