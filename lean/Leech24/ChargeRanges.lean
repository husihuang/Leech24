import Leech24.ChargeTests
import Leech24.ChargeSecant

/-!
# Interpolation on the two ranges and the unbounded final interval
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {K : ℝ}

variable {l u c X Y p r₀ : ℝ}

variable {J L₀ : ℝ}

theorem Charge.Window.band {m : Charge} {a b : ℝ} (h : m.Window l u)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : m.endpoint l < a) (hb : m.endpoint u < b)
    (hh : caps d) (hd : ∑ i, d i = 0) (hu : ∀ i, d i ≤ l+p*(u-l)) :
    m.value d ≤ (1-p)*a + p*b := by
  have hl : l ≤ l+p*(u-l) := le_add_of_nonneg_right (mul_nonneg hp (sub_nonneg.mpr h.hi))
  have hr : l+p*(u-l) ≤ u := by
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h.hi) hp']
  apply (h.upper hl hr hh hd hu).trans
  apply (h.interpolate hl hr (p := p) (by ring)).trans
  exact add_le_add (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left hb.le hp)

def target9 (J L : ℝ) := min L (2*(J-23)/9)

theorem range10 (hl : 56 ≤ J) (hu : J ≤ 94) (h : caps d) (hd : ∑ i, d i = 0)
    (hb : ∀ i, d i ≤ 0.184*J + 12.5) : charge10.value d < target9 J 10 := by
  let p := (J-56)/38
  have hp : 0 ≤ p := by unfold p; linarith
  have ht : p ≤ 1 := by unfold p; linarith
  have hh := charge10_tests.band hp ht charge10_ends.1 charge10_ends.2 h hd
    (fun i => by unfold p; linarith only [hb i,hl,hu])
  unfold p at hh
  exact lt_min (by linarith) (by linarith)

theorem range18 (hl : 94 ≤ J) (hu : J ≤ 119) (h : caps d) (hd : ∑ i, d i = 0)
    (hb : ∀ i, d i ≤ 0.184*J + 12.5) : charge18.value d < target9 J 18 := by
  let p := (J-94)/25
  have hp : 0 ≤ p := by unfold p; linarith
  have ht : p ≤ 1 := by unfold p; linarith
  have hh := charge18_tests.band hp ht charge18_ends.1 charge18_ends.2 h hd
    (fun i => by unfold p; linarith only [hb i,hl,hu])
  unfold p at hh
  exact lt_min (by linarith) (by linarith)

theorem range_top (hl : 119 ≤ J) (h : caps d) (hd : ∑ i, d i = 0) :
    charge18.value d < target9 J 18 := by
  have hh := charge18_tests.upper charge18_tests.hi le_rfl h hd (fun i => (h.single i).le)
  exact lt_min (by linarith [charge18_ends.2]) (by linarith [charge18_ends.2])

end
end Leech24.Rigidity
