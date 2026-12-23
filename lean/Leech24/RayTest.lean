import Leech24.RayDescent

/-!
# A finite ray test that is sufficient for strict primal feasibility
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

namespace Ray

def PositiveTest (d : Fin n → ℝ) (B : ℝ) :=
  ∀ V : Ray n, V.Feasible → 0 < V.a →
    ∃ W : Ray n, W.Feasible ∧ 0 < W.a ∧ W.active ⊆ V.active ∧ 0 < W.price d B

theorem price_positive (hd : 0 < ∑ i, d i) (ht : PositiveTest d B)
    (V : Ray n) (hv : V.Feasible) (ha : 0 < V.a) : 0 < V.price d B := by
  suffices ∀ k : ℕ, ∀ X : Ray n, X.active.card = k → X.Feasible → 0 < X.a → 0 < X.price d B by
    exact this _ V rfl hv ha
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro X hx hf hp
    obtain ⟨W,hw,he,hs,hu⟩ := ht X hf hp
    obtain ⟨t,ht',hz,hl⟩ := step hf he hw hs
    have hh : 0 ≤ (X.sub W t).price d B := by
      rcases hz.level.eq_or_lt with h0|h0
      · exact hz.flat h0.symm hd B
      exact (ih _ (hl.trans_eq hx) _ rfl hz h0).le
    rw [sub_price] at hh
    exact (mul_pos ht' hu).trans_le (sub_nonneg.mp hh)

theorem primal (hd : 0 < ∑ i, d i) (ht : PositiveTest d B) : StrictSolution d B := by
  by_contra hh
  obtain ⟨a,p,_,hp,he,hu,hb⟩ := dual_obstruction hh
  let V : Ray n := ⟨a,p⟩
  have hv : V.Feasible := ⟨hp,hu⟩
  exact hb.not_gt (price_positive hd ht V hv (hv.obstruction hd he hb))

theorem exclusion (V : Ray n) (h : V.Feasible) (ha : 0 < V.a)
    (t : Fin n → ℝ) (ht : 0 < ∑ i, t i)
    (hp : ∀ i, lap t i < 0 → ¬ 0 < V.p i)
    (hu : ∀ i, 0 < t i → ¬ 0 < V.u i) : False := by
  have hs (i : Fin n) : t i * V.u i ≤ lap t i * V.p i := by
    have h1 : t i * V.u i ≤ 0 := by
      rcases le_or_gt (t i) 0 with he|he
      · exact mul_nonpos_of_nonpos_of_nonneg he (h.2 i)
      exact mul_nonpos_of_nonneg_of_nonpos he.le (le_of_not_gt (hu i he))
    apply h1.trans
    rcases le_or_gt 0 (lap t i) with he|he
    · exact mul_nonneg he (h.1 i)
    exact mul_nonneg_of_nonpos_of_nonpos he.le (le_of_not_gt (hp i he))
  have hh := sum_le_sum (s := univ) (fun i _ => hs i)
  simp only [u,mul_add,sum_add_distrib,← sum_mul,lap_adj t V.p] at hh
  linarith only [hh,mul_pos ht ha]

end Ray

end
end Leech24.Cycles
