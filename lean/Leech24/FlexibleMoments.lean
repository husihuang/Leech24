import Leech24.FlexibleIndex

/-!
# The radical expression for the trace and the full second-moment estimate (G6)
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem Prepared.trace_max (a : Prepared f t s) :
    tr t ≤ 2*Real.sqrt ((s+1/2000000)*(23-22*s+1/2000000)) - 22*s + 2/2000000 := by
  have hp : 0 ≤ (s+1/2000000)*(23-22*s+1/2000000) :=
    mul_nonneg (by linarith only [a.pos]) (by linarith only [a.small])
  have hh := a.trace_sq
  unfold room at hh
  nlinarith only [hh,a.trace_pos,a.pos,Real.sqrt_nonneg ((s+1/2000000)*(23-22*s+1/2000000)),
    Real.sq_sqrt hp]

theorem Prepared.squares_le (a : Prepared f t s) {w : ℝ}
    (hw : ∀ i, tail t i ≤ w) :
    sqs t ≤ 4*(s+1/2000000)*(1+w)-2*s*tr t-24*s^2 := by
  have hp : 0 ≤ 1+w := by linarith only [hw 0,a.tail_lower 0,a.pos]
  have hi (i : Fin 23) : (1*tail t i+s)^2 ≤ (1+w)*price s (tail t i) := by
    have hh : 0 < 1+tail t i := a.den _
    rw [one_mul]
    calc
      _ = (1+tail t i)*price s (tail t i) := by rw [price,mul_div_cancel₀ _ hh.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hw i])
        (by unfold price; positivity)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [a.squares_sum,← Finset.mul_sum] at ht
  have hv := a.sum_price
  unfold room at hv
  linarith only [ht,mul_le_mul_of_nonneg_left hv hp]

theorem Prepared.moment_sharp (a : Prepared f t s) :
    sqs t ≤ 4*s + 2*s*tr t - 108*s^2 + 5/2000000 := by
  let w := min (tr t - 21*s) (185/1000)
  have hw (i : Fin 23) : tail t i ≤ w := le_min (a.tail_budget i) (a.tight i.succ).le
  have h₁ : w ≤ tr t - 21*s := min_le_left _ _
  have h₂ : w ≤ 185/1000 := min_le_right _ _
  linarith only [a.squares_le hw,mul_le_mul_of_nonneg_left h₁ a.pos,h₂]

theorem Prepared.squares_strict (a : Prepared f t s) : sqs t < min (5*s) 0.048 := by
  have hh := a.squares_le (w := 185/1000) fun i => (a.tight i.succ).le
  exact lt_min (by linarith only [hh,a.floor,sq_nonneg s,mul_nonneg a.pos a.trace_pos])
    (by linarith only [hh,a.small,sq_nonneg s,mul_nonneg a.pos a.trace_pos])

theorem Prepared.eq_G6 (a : Prepared f t s) :
    (tr t+24*s)^2 ≤ 4*(s+1/2000000)*(23+tr t+s) ∧ 22*s ≤ tr t ∧
    tr t ≤ 2*Real.sqrt ((s+1/2000000)*(23-22*s+1/2000000)) - 22*s + 2/2000000 ∧
    sqs t < min (5*s) 0.048 :=
  ⟨a.trace_sq,a.trace_min,a.trace_max,a.squares_strict⟩

end
end Leech24.Extraction.Flexible
