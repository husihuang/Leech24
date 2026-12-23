import Leech24.HeightSides

/-!
# Height inequalities with both upper bounds on squared distance (G3)
-/
namespace Leech24.Relaxed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Voronoi Filter Metric Finset
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p u y d w x z : V} {a : ℝ}

variable {s : Finset V} {R c B : ℝ} {e : V → ℝ}

theorem eq_G3 (hm : MinSq (L : Set V) 4)
    (hd : ∀ x ∈ s, x ∈ L ∧ q (x-p) ≤ B ∧ q (x-p) ≤ 2+c)
    (hb : 0 ≤ B) (hc : 0 ≤ c) (y : V) :
    ((∀ x ∈ s, 0 ≤ ⟪y,x-p⟫) → ∑ x ∈ s, ⟪y,x-p⟫^2 ≤ (B+s.card*c)*q y) ∧
    ∑ x ∈ s, ⟪y,x-p⟫^2 ≤ (2*B+s.card*c)*q y := by
  have he (x) (hx : x ∈ s) : x ∈ L ∧ q (x-p) ≤ min B 2+c := by
    obtain ⟨h,h₁,h₂⟩ := hd x hx
    refine ⟨h,?_⟩
    rcases le_total B 2 with hl|hl
    · rw [min_eq_left hl]; linarith only [h₁,hc]
    rw [min_eq_right hl]; exact h₂
  have hm' : 0 ≤ min B 2 := le_min hb zero_le_two
  have hu : min B 2 ≤ B := min_le_left _ _
  constructor
  · intro hp
    rw [mul_comm _ (q y)]
    exact (side hm he (min_le_right _ _) hm' hc hp).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hu]) (q_nonneg y))
  rw [mul_comm _ (q y)]
  exact (sides hm he (min_le_right _ _) hm' hc y).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hu]) (q_nonneg y))

end
end Leech24.Relaxed
