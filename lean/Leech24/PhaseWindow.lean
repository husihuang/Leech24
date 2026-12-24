import Leech24.PhaseRange
import Leech24.PhaseTotalDisk
import Leech24.PhaseSums
import Leech24.PhaseProducts
import Leech24.PhaseProductIdentity

/-!
# Propagating the disks through both integer parities and all forty-eight cosets
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

open Enclose

def TableOK (t : Test) := ∀ j : ℕ, j ≤ 1 → keys.all (verifyEntry t j) = true

theorem checks {t : Test} (hc : TableOK t) {j : ℕ} (hj : j ≤ 1)
    (x : X) (i : Ax) :
    HasSum (scalar t j (level i) (num x i)) (component t j x i) ∧
    (record t j (level i) (num x i)).Has (component t j x i) := by
  exact verifyEntry_ok (List.all_eq_true.mp (hc j hj) _ (listed x i))

theorem bound_product {t : Test} (hc : TableOK t) {j : ℕ} (hj : j ≤ 1) (x : X) :
    (productDisk t j x).Has (whole t j x) :=
  diskProduct_ok _ _ (fun i => (checks hc hj x i).2)

theorem sum_grid {t : Test} (hc : TableOK t) (x : X) :
    gridSum t x = (whole t 0 x+whole t 1 x)/2 := by
  have hs (j : ℕ) (hj : j ≤ 1) :
      HasSum (fun v : ZVec => ∏ i, scalar t j (level i) (num x i) (v i)) (whole t j x) :=
    rectangular (fun i => scalar t j (level i) (num x i)) (component t j x)
      (fun i => (checks hc hj x i).1)
  apply HasSum.tsum_eq
  apply parity_sum (testPrimal t (point x))
  · exact (hs 0 (by decide)).congr_fun fun v => (eq_zero_test t x v).symm
  exact (hs 1 (by decide)).congr_fun fun v => (eq_one_test t x v).symm

theorem enclose_total {t : Test} (hc : TableOK t) :
    (totalDisk t).Has (2*total t) := by
  rw [total,Finset.mul_sum]
  refine addX_ok _ _ fun x => ?_
  rw [sum_grid hc,two_mul,add_halves]
  exact (bound_product hc (by decide : 0 ≤ 1) x).add (bound_product hc le_rfl x)

theorem window {t : Test} {low high : ℤ} (hc : TableOK t) (hb : bounded t low high = true) :
    (low:ℝ) < (2*total t).re ∧ (2*total t).re < (high:ℝ) := by
  simp only [bounded,decide_eq_true_eq] at hb
  have hh := (enclose_total hc).project
  constructor
  · apply lt_of_mul_lt_mul_right _ real_scale.le
    rw [mul_comm (2*total t).re]
    exact lt_of_lt_of_le (by exact_mod_cast hb.1) hh.1
  apply lt_of_mul_lt_mul_right _ real_scale.le
  rw [mul_comm (2*total t).re]
  exact lt_of_le_of_lt hh.2 (by exact_mod_cast hb.2)

end
end Leech24.PhaseTest
