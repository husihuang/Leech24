import Leech24.ThreeTerms

/-!
# Centered residues and the exact change in degree in (B7)
-/
namespace Leech24.Ternary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Counting
variable {p s d : ℕ} {h k : ℤ} {a b r z : ZVec} {N : Submodule ℤ Space} {c : code N}

def Reduced (p : ℕ) (b : ZVec) := ∀ i, -(p:ℤ) < b i ∧ b i ≤ p

def changeAt (p : ℕ) (x : ℤ) (j : Fin 3) : ℕ :=
  if j = 0 then 0 else if j = 1 then ((p:ℤ)-x).toNat else ((p:ℤ)+x).toNat

def degreeB (p : ℕ) (b : ZVec) (u : Choice) := ∑ i, changeAt p (b i) (u i)
def signB (u : Choice) := ∑ i, move (u i)

variable (hr : Reduced p b)
include hr

theorem centered_zero (i : Ax) : lift₀ p (base b i) = 0 := by
  have := hr i
  rw [lift₀,base,Int.ediv_eq_zero_of_lt (by omega) (by omega),neg_zero]

theorem centered_value (i : Ax) : remainder p (base b i) = -2*b i := by
  rw [← lift₀_eq,centered_zero hr,centered,mul_zero,add_zero,base]

theorem translated_sum (u : Choice) : tot (translate p (base b) u) = signB u := by
  simp only [tot_eq,translate,centered_zero hr,zero_add,signB]

theorem cost_double (u : Choice) : Counting.cost p (base b) u = 2*degreeB p b u := by
  rw [Counting.cost,degreeB,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Counting.extra,centered_value hr,changeAt]
  split_ifs <;> omega

theorem baseline : floorSq p (base b) = 4*Frame.energy b := by
  rw [floorSq,energy_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [centered_value hr,mul_pow]
  have := sq_nonneg (b i)
  norm_num
  omega

set_option maxHeartbeats 850000 in
theorem essential (hp : family p) (hs : s ≤ cutoff p) (hb : 2 ∣ tot b)
    (hsb : s = Frame.energy b + 4*p*d) (h : ℤ) :
    Set.BijOn (liftPoint p b)
      {u | 2 ∣ signB u - tag b h ∧ degreeB p b u = d} (lifts p b h s) := by
  have hd : floorSq p (base b) + 8*p*(2*d) = 4*s := by rw [baseline hr,hsb]; ring
  have he := lifting hp hs hb hd h
  simp only [valid,translated_sum hr,cost_double hr,Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)] at he
  exact he

end
end Leech24.Ternary
