import Leech24.PhaseGenerators

/-!
# The subgroup of order eight and its translated representatives
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

def inc (u : H) : X := (u.1,u.2.1,if u.2.2 = 0 then 0 else 2,0)

theorem inc_add : ∀ e f : H, inc (e+f) = inc e + inc f := by decide +kernel

theorem inc_double : ∀ e : H, inc e + inc e = 0 := by decide +kernel

theorem inc_injective : Function.Injective inc := by
  exact (by decide +kernel : ∀ e f : H, inc e = inc f → e = f)

theorem all_two : ∀ x : X, x+x = 0 ↔ ∃ e : H, x = inc e := by decide +kernel

theorem count : Fintype.card X = 48 ∧ Fintype.card H = 8 := by
  simp [X,H,Bin,ZMod.card]

theorem binary : ∀ i : Bin, i = 0 ∨ i = 1 := by decide

def lift (e : H) :=
  (e.1.val:ℝ) • a + (e.2.1.val:ℝ) • b + (e.2.2.val:ℝ) • r

theorem alt (e : H) : rep (inc e) - lift e ∈ grid := by
  obtain ⟨u,v,w⟩ := e
  rcases binary w with rfl|rfl
  · simp [rep,lift,inc]
  have hc : ((2 : ZMod 4).val:ℝ) = 2 := by norm_num [show (2 : ZMod 4).val = 2 by decide]
  have he : (2:ℝ) • c - r = basisVec 3 + basisVec 4 := by
    rw [c,r,smul_add,smul_smul,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,
      one_smul,add_sub_add_right_eq_sub,← sub_smul]
    norm_num
  have h10 : (1:Bin) ≠ 0 := by decide
  simp only [rep,inc,lift,hc,if_neg h10,ZMod.val_zero,Nat.cast_zero,zero_smul,
    add_zero,ZMod.val_one,Nat.cast_one,one_smul,add_sub_add_left_eq_sub,he]
  exact pair_grid _ _

def lifts : TwoLifts grid H where
  rep := lift
  dbl e := by
    obtain ⟨z,hz,he⟩ := rep_add (inc e) (inc e)
    rw [inc_double,rep_zero] at he
    have hm : rep (inc e)+rep (inc e) ∈ grid := by
      rw [eq_neg_of_add_eq_zero_left he.symm]
      exact grid.neg_mem hz
    rw [show lift e+lift e = (rep (inc e)+rep (inc e)) -
      ((rep (inc e)-lift e)+(rep (inc e)-lift e)) by abel]
    exact grid.sub_mem hm (grid.add_mem (alt _) (alt _))
  add e f := by
    obtain ⟨z,hz,he⟩ := rep_add (inc e) (inc f)
    rw [← inc_add] at he
    refine ⟨_,grid.sub_mem (grid.add_mem (grid.add_mem (alt e) (alt f)) hz) (alt (e+f)),?_⟩
    rw [he]
    abel

def reps : Representatives lifts X where
  rep := rep
  inc := inc
  compat e x := by
    obtain ⟨z,hz,he⟩ := rep_add x (inc e)
    refine ⟨_,grid.add_mem (alt e) hz,?_⟩
    rw [he]
    change _ = rep x + (lift e + _)
    abel

end
end Leech24.PhaseTest
