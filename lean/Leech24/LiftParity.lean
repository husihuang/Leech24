import Leech24.HalfCode

/-!
# Carries, the quadratic translation parity and the linear height
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space}

def offset (c : code N) := (mem_code.mp c.property).choose

def liftWord (c : code N) := half c.val + iv (offset c)
def offsetInt (c : code N) := tot (offset c)
def height (c : code N) := offsetInt c + wt c.val / 2
def parityE (c : code N) := (offsetInt c : ZMod 2)
def heightBit (c : code N) := (height c : ZMod 2)

theorem lift_mem (c : code N) : liftWord c ∈ N := (mem_code.mp c.property).choose_spec

theorem ExactGrid.offset_iff (hN : ExactGrid N) (c : code N) (z : ZVec) :
    half c.val + iv z ∈ N ↔ 2 ∣ tot z - offsetInt c :=
  hN.competing _ (lift_mem c)

theorem ExactGrid.offset_mod (hN : ExactGrid N) (c : code N) (z : ZVec) :
    half c.val + iv z ∈ N ↔ (tot z : ZMod 2) = parityE c := by
  rw [hN.offset_iff,parityE,eq_comm,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  norm_num

theorem ExactGrid.offset_add (hN : ExactGrid N) (c d : code N) :
    parityE (c+d) = parityE c + parityE d + (meet c.val d.val : ZMod 2) := by
  have hh := (hN.offset_mod (c+d) (offset c + offset d + carry c.val d.val)).mp
    (add_reps (lift_mem c) (lift_mem d))
  rw [map_add,map_add,Int.cast_add,Int.cast_add] at hh
  exact hh.symm

theorem ExactGrid.height_sum (hN : ExactGrid N) (c : code N) :
    (∑ i, liftWord c i) = (height c:ℝ) := by
  have h₁ : (∑ i, liftWord c i) = (1/2)*(wt c.val:ℝ)+(offsetInt c:ℝ) := by
    simp [liftWord,half,wt,offsetInt,tot_eq,Finset.sum_add_distrib,Finset.mul_sum]
  have h₂ : 2*(wt c.val/2) = wt c.val := by
    have := hN.even_wt c.property
    omega
  have h₃ : (2:ℝ)*((wt c.val/2:ℤ):ℝ) = (wt c.val:ℝ) := by exact_mod_cast h₂
  rw [height,Int.cast_add]
  linarith

theorem ExactGrid.height_psi (hN : ExactGrid N) (c : code N) :
    psi (liftWord c) = ↑(height c:ℝ) := by
  change (↑(∑ i, liftWord c i):AddCircle (2:ℝ)) = _
  rw [hN.height_sum]

theorem ExactGrid.height_add (hN : ExactGrid N) (c d : code N) :
    heightBit (c+d) = heightBit c + heightBit d := by
  have ha := hN.even_wt c.property
  have hb := hN.even_wt d.property
  have he : wt (c+d).val / 2 = wt c.val / 2 + wt d.val / 2 - meet c.val d.val := by
    change wt (c.val+d.val) / 2 = _
    have := wt_add c.val d.val
    omega
  have hh := hN.offset_add c d
  unfold parityE at hh
  unfold heightBit height
  rw [he,Int.cast_add,hh]
  push_cast
  ring

def ExactGrid.heightMap (hN : ExactGrid N) : code N →ₗ[ZMod 2] ZMod 2 where
  toFun := heightBit
  map_add' := hN.height_add
  map_smul' a c := by
    have h₀ : heightBit (0 : code N) = 0 := by
      have h := hN.height_add 0 0
      rw [add_zero] at h
      exact (add_left_cancel ((add_zero _).trans h).symm)
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with h|h <;> simp [h,h₀]

end
end Leech24.Frame
