import Leech24.LiftedAngle
import Leech24.AngleWeight
import Leech24.ChooseLine

/-!
# The regularized angular weight and its finite support
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Angle Real
variable {w : Node → Space} {i j : Node} {P : Diagram}

open MeasureTheory
variable {L : Submodule ℤ Space} {x : Space} {s : ℝ}

def edgeFactor (s : ℝ) := if 4 ≤ s ∧ s ≤ 8.000004 then
  √(s/2) * (edgeV ((s/4-1)/fac) ^ (p+1) / edgeU ((s/4-1)/fac) ^ p) else 0

def core (L : Submodule ℤ Space) (v : Space) := Selection.mark L v * edgeFactor (q v)

def weighted (s z : ℝ) := rate * fac^12 / 1.001 * (z * edgeFactor s)

def edgeTotal (L : Submodule ℤ Space) :=
  ∑' x : L, weighted (q x.val) (Selection.mark L x.val)

theorem edgeFactor_nonneg (s : ℝ) : 0 ≤ edgeFactor s := by
  unfold edgeFactor
  split
  next h =>
    have h₁ : 0 ≤ (s/4-1)/fac := div_nonneg (by linarith [h.1]) fac_pos.le
    have h₂ : (s/4-1)/fac ≤ 1 := (div_le_iff₀ fac_pos).mpr (by unfold fac; linarith [h.2])
    obtain ⟨hu,hv,_⟩ := Bernstein.signs_H3 h₁ h₂
    have hu' : 0 ≤ edgeU ((s/4-1)/fac) := by linarith
    have hv' : 0 ≤ edgeV ((s/4-1)/fac) := by linarith
    exact mul_nonneg (sqrt_nonneg _)
      (div_nonneg (Real.rpow_nonneg hv' _) (Real.rpow_nonneg hu' _))
  next => exact le_rfl

theorem core_nonneg (L : Submodule ℤ Space) (x : Space) : 0 ≤ core L x :=
  mul_nonneg (Selection.mark_nonneg _ _) (edgeFactor_nonneg _)

theorem value (h : s = 4*(1+fac*P.x i j)) (hu : s ≤ 8.000004) :
    edgeFactor s = √(s/2) * P.F i j := by
  have hx := mul_nonneg fac_pos.le (P.nonneg i j)
  rw [edgeFactor,if_pos (show 4 ≤ s ∧ s ≤ 8.000004 from ⟨by linarith,hu⟩),
    show (s/4-1)/fac = P.x i j by rw [div_eq_iff fac_pos.ne']; linarith]
  rfl

variable [DiscreteTopology L]
theorem core_sum (L : Submodule ℤ Space) [DiscreteTopology L] :
    Summable fun x : L => core L x.val := by
  let s := (finite_balls L 8.000004).toFinset
  have hs x (hx : x ∈ s) : x ∈ L := ((finite_balls L 8.000004).mem_toFinset.mp hx).1
  have hf x (hx : x ∈ L) (hn : x ∉ s) : core L x = 0 := by
    have hq : ¬q x ≤ 8.000004 := fun h => hn ((finite_balls L _).mem_toFinset.mpr ⟨hx,h⟩)
    simp [core,edgeFactor,hq]
  exact (Switch.hasSum_on_finset s _ hs hf).summable

theorem sum_weighted (L : Submodule ℤ Space) [DiscreteTopology L] :
    HasSum (fun v : L => weighted (q v.val) (Selection.mark L v.val))
      (rate * fac^12 / 1.001 * ∑' v : L, core L v.val) :=
  (core_sum L).hasSum.mul_left _

theorem edgeTotal_eq (L : Submodule ℤ Space) [DiscreteTopology L] :
    edgeTotal L = rate * fac^12 / 1.001 * ∑' v : L, core L v.val :=
  (sum_weighted L).tsum_eq

end
end Leech24.Lifted
