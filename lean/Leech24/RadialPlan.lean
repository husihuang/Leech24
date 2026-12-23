import Leech24.TransferEdges
import Leech24.RampTest
import Leech24.DensitySign

/-!
# The radial correction at an arbitrary squared norm
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d x t : ℝ} {s : Bool}

open Frame

structure Plan where
  gap : ℚ
  k : ℚ
  weights : List ℚ
  tr : Transfer

def weightsGood (l : List ℚ) :=
  decide (l.length ≤ 20) && l.all (fun x => decide (0 ≤ x))

namespace Plan
variable {p : Plan}

def check (p : Plan) :=
  decide (0 ≤ p.gap) && decide (p.gap ≤ 2/25) && weightsGood p.weights &&
    (decide (p.gap = 0) || p.tr.test)

structure Valid (p : Plan) : Prop where
  nonneg : 0 ≤ p.gap
  upper : p.gap ≤ 2/25
  length : p.weights.length ≤ 20
  positive : ∀ u ∈ p.weights, 0 ≤ u
  admissible : 0 < p.gap → p.tr.coeff.Valid

theorem check_ok (hc : p.check = true) : p.Valid := by
  simp only [check,weightsGood,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  exact ⟨hc.1.1.1,hc.1.1.2,hc.1.2.1,hc.1.2.2,fun h => Transfer.valid (hc.2.resolve_left h.ne')⟩

def transfer (p : Plan) (x : ℝ) :=
  if p.gap = 0 then 0 else p.tr.coeff.radial p.gap x

def cost (p : Plan) (x : ℝ) :=
  (p.k:ℝ)*weight x + p.transfer x - weightSum |x-8| 1 p.weights * Window.diff x

def side (p : Plan) (s : Bool) (d : ℝ) :=
  (p.k:ℝ)*height s + p.tr.eval p.gap s d -
    weightSum d 1 p.weights * (Window.h (Window.dev (axis s d)) - 24*height s)

theorem side_eq (p : Plan) (hd : 0 < d) (hx : 0 < axis s d) :
    p.cost (axis s d) = p.side s d := by
  have hw : weight (axis s d) = height s := by
    rw [weight,if_neg hx.ne']
    cases s <;> simp [height,axis,hd,hd.le,hd.ne']
  have ht : p.transfer (axis s d) = p.tr.eval p.gap s d := by
    rw [transfer,Transfer.eval]
    split
    · rfl
    rw [Switch.Coeff.radial,if_neg hx.ne']
    cases s
    · simp [axis,not_lt.mpr hd.le]
    simp [axis,hd]
  rw [cost,side,Window.diff,dist_axis hd.le,ht,hw]

end Plan
end
end Leech24.Radial
