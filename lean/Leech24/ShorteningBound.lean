import Leech24.ShorteningRows
import Leech24.PriceSound
import Mathlib.Data.Real.Basic

/-!
# Fractional masses and size-independent bounds for the shortened code
-/
namespace Leech24.Shortened
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset
variable {m t : ℕ} {S : Scheme} {z : Record}

/-- The origin carries one unit. Every retained nonzero type has already
passed the pair test with the origin. Only the rows of this particular
certificate are assumed. No cardinality appears in these hypotheses. -/
structure Mixture (S : Scheme) (rs : Rates) where
  T : Finset Kind
  mass : Kind → ℝ
  nn : ∀ i ∈ T, 0 ≤ mass i
  support : ∀ i ∈ T, nontrivialKind S i
  pair : ∀ i ∈ T, ∀ k s, admissibleRow S.p k s →
    amount S origin k s + amount S i k s ≤ (layerLimit S.p s:ℤ)
  rows : ∀ (a : ℕ) (q : Rate), (a,q) ∈ rs →
    (q.tariff S origin:ℝ) + (∑ i ∈ T, mass i * (q.tariff S i:ℝ)) ≤ (q.ceiling S.p:ℝ)

namespace Mixture

def total {rs : Rates} (D : Mixture S rs) := 1 + ∑ i ∈ D.T, D.mass i

variable {rs : Rates} (D : Mixture S rs)

theorem sum_rows (qs : Rates) (h : ∀ x ∈ qs, x ∈ rs) :
    (tariff S origin qs : ℝ) + (∑ i ∈ D.T, D.mass i * (tariff S i qs:ℝ)) ≤
      (ceilingCost S.p qs:ℝ) := by
  induction qs with
  | nil => simp [tariff,ceilingCost]
  | cons x qs ih =>
    obtain ⟨a,q⟩ := x
    have ha := D.rows a q (h _ (List.mem_cons_self ..))
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have he (i : Kind) : D.mass i * ((a:ℝ) * (q.tariff S i:ℝ)) =
        (a:ℝ) * (D.mass i * (q.tariff S i:ℝ)) := by ring
    simp only [tariff,ceilingCost,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      mul_add,he,sum_add_distrib,← mul_sum]
    linarith only [ht,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) a)]

theorem lower {r b : ℕ} (hc : checkAll S rs r b) (i : Kind) (hi : i ∈ D.T) :
    (r:ℤ) ≤ tariff S i rs := by
  have hh := checkAll_at hc (D.support i hi)
  unfold checkKind at hh
  dsimp only at hh
  split at hh
  next => exact of_decide_eq_true hh
  next =>
    simp only [forbidden,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact False.elim (hh.2.not_ge (D.pair _ hi _ _ hh.1))

theorem bound {r b : ℕ} (hc : checkAll S rs r b) :
    (D.total-1)*(r:ℝ) ≤ (ceilingCost S.p rs:ℝ) - (tariff S origin rs:ℝ) := by
  rw [total,add_sub_cancel_left,sum_mul]
  refine le_trans (sum_le_sum ?_) (le_sub_iff_add_le'.mpr (D.sum_rows rs (fun _ h => h)))
  intro i hi
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast D.lower hc i hi) (D.nn i hi)

end Mixture

theorem table_B5 (h : Listed m t) :
    (record m t).upper < required m t ∧ Rounded (record m t) ∧
    ∀ D : Mixture (problem m t) (record m t).rows, D.total ≤ ((record m t).upper:ℝ) := by
  obtain ⟨ht,hr,he,_,hc⟩ := checked h
  refine ⟨ht,hr,?_⟩
  intro D
  have hb : (D.total-1)*((record m t).r:ℝ) ≤ ((record m t).b:ℝ) := by
    rw [← he,rightSide,Int.cast_sub]
    exact D.bound hc
  unfold Rounded at hr
  split at hr
  next hn =>
    have hl : 0 ≤ D.total-1 := by
      rw [Mixture.total,add_sub_cancel_left]
      exact sum_nonneg D.nn
    have hh : ((record m t).b:ℝ) < 0 := by exact_mod_cast hn
    exact False.elim (hh.not_ge ((mul_nonneg hl (Nat.cast_nonneg _)).trans hb))
  have hp : (0:ℝ) < (record m t).r := by exact_mod_cast hr.1
  have hm : ((record m t).b:ℝ) ≤ (((record m t).upper:ℝ)-1)*(record m t).r := by
    exact_mod_cast hr.2.2
  exact (sub_le_sub_iff_right (1:ℝ)).mp (le_of_mul_le_mul_right (hb.trans hm) hp)

end
end Leech24.Shortened
