import Leech24.ChangeMagnitudes

/-!
# The exact change costs as formulas in the profile
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

theorem cheap3_eq (hB : Reduced 3 B) :
    best (close 3 B) 3 1 = cheap3 (many B 0) (many B 1) (many B 2) (many B 3) := by
  have h₁ := low_close_next hB (by decide : 0 < 3)
  have h₂ := low_close_next hB (by decide : 1 < 3)
  rw [best,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,
    h₂,h₁,low_close_zero hB,zero_add]
  rfl

theorem cheap7_eq (hB : Seven B) (k : ℕ) :
    best (close 7 B) 6 k =
    cheap7 (many B 1) (many B 2) (many B 3) (many B 4) (many B 5) (many B 6) k := by
  have h₀ : low (close 7 B) 0 = 0 := by
    rw [low_close_zero hB.reduced]
    by_contra! hn
    obtain ⟨i,hi⟩ := many_pos.mp (Nat.pos_of_ne_zero hn)
    have := hB i
    omega
  have h₁ := low_close_next hB.reduced (by decide : 0 < 7)
  have h₂ := low_close_next hB.reduced (by decide : 1 < 7)
  have h₃ := low_close_next hB.reduced (by decide : 2 < 7)
  have h₄ := low_close_next hB.reduced (by decide : 3 < 7)
  have h₅ := low_close_next hB.reduced (by decide : 4 < 7)
  rw [best,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_succ,sum_range_zero,h₅,h₄,h₃,h₂,h₁,h₀]
  simp only [zero_add,Nat.sub_zero]
  rfl

theorem dear7_eq (hB : Seven B) :
    best (far 7 B) 13 1 =
    dear7 (many B 1) (many B 2) (many B 3) (many B 4) (many B 5) (many B 6) := by
  have h₀ : (∑ j ∈ range 8, (1-low (far 7 B) j)) = 8 := by
    have he (i : ℕ) (hi : i ∈ range 8) : 1-low (far 7 B) i = 1 := by
      rw [low_far_zero hB (Nat.le_of_lt_succ (mem_range.mp hi)),Nat.sub_zero]
    rw [sum_congr rfl he];simp
  rw [best,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,h₀,
    low_far_next B (by decide : 7 ≤ 11),low_far_next B (by decide : 7 ≤ 10),
    low_far_next B (by decide : 7 ≤ 9),low_far_next B (by decide : 7 ≤ 8),
    low_far_next B (by decide : 7 ≤ 7),low_far_zero hB (by decide : 7 ≤ 7),zero_add]
  rfl

theorem energy3 (hB : Reduced 3 B) :
    Frame.energy B = many B 1+4*many B 2+9*many B 3 := by
  rw [energy_radius]
  simp only [many_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have ht := small_radius hB i
  interval_cases hg : radiusAt B i <;> norm_num

theorem energy7 (hB : Seven B) :
    Frame.energy B = many B 1+4*many B 2+9*many B 3+16*many B 4+25*many B 5+36*many B 6 := by
  rw [energy_radius]
  simp only [many_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨h₁,h₂⟩ := hB i
  interval_cases hg : radiusAt B i <;> norm_num

end
end Leech24.Comparison
