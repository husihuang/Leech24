import Leech24.Equation7

/-!
# The radial function in (8) and the two group means

The cutoff at t = 5 is harmless as all three long coordinates
vanish there. At t = 2 the indicator is strictly zero.
-/
namespace Leech24.Switch
noncomputable section
open scoped Classical

variable {X : Type*} {A B : Finset X} {k m n z : ℕ} {f : X → ℝ} {u v : ℝ}

structure Coeff where
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ
  c₅ : ℝ
  c₆ : ℝ

namespace Coeff

def test (a : Coeff) (n : ℕ) (d u v : ℝ) :=
  a.c₁*n + a.c₂*(n*u) + a.c₃*(72+n*u-((24-n : ℕ) : ℝ)*v) +
    a.c₄ + a.c₅*(2-d) - a.c₆ * Q n u v

def Valid (a : Coeff) :=
  a.c₃ ≤ 0 ∧ a.c₆ ≤ 0 ∧ ∀ n : ℕ, n ≤ 24 → ∀ d u v : ℝ,
    1 ≤ d → d ≤ 2 → 0 ≤ u → u ≤ 2-d → 0 ≤ v → v ≤ 3 → 0 ≤ a.test n d u v

def long (a : Coeff) (w : ℝ) :=
  (if 0 < w then a.c₁ else 0) + a.c₂ * max 0 w + a.c₃ * (3+w)

def short (a : Coeff) (d : ℝ) :=
  if d < 2 then a.c₄ + a.c₅*(2-d) else
  -24 * a.c₃ * max 0 (5-d) - (if d < 4 then 4048*a.c₆ else 0)

def radial (a : Coeff) (g s : ℝ) :=
  if s = 0 then 0 else if s < 8 then a.short ((8-s)/g) else
  if s < 8+5*g then a.long (2-(s-8)/g) else 0

theorem sum_score (s : Finset X) (hs : s.card ≤ 24) (f : X → ℝ) :
    ∑ x ∈ s, (3 + f x) =
      72 + (nPos s f : ℝ)*meanU s f - ((24-nPos s f : ℕ) : ℝ)*meanV s f := by
  have hh := nPos_card s f
  have h := (groups s f)
  have he : ∑ x ∈ s, f x = ∑ x ∈ posGroup s f, f x + ∑ x ∈ negGroup s f, f x := by
    rw [← Finset.sum_union h.1,h.2]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, he, meanU_sum, meanV_sum hs,
    Nat.cast_sub (show nPos s f ≤ 24 by omega)]
  have hn : (nPos s f : ℝ) + (negGroup s f).card = s.card := by exact_mod_cast hh
  norm_num
  linarith

theorem long_sum (a : Coeff) (s : Finset X) (hs : s.card ≤ 24) (f : X → ℝ) :
    ∑ x ∈ s, a.long (f x) = a.c₁ * (nPos s f : ℝ) + a.c₂ * (nPos s f * meanU s f)
      + a.c₃ * (72 + nPos s f * meanU s f - ((24-nPos s f : ℕ) : ℝ)*meanV s f) := by
  have hp (x : X) : max 0 (f x) = if 0 < f x then f x else 0 := by
    split
    · exact max_eq_right (by linarith)
    · exact max_eq_left (by linarith)
  unfold long
  simp_rw [hp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter, ← Finset.sum_filter, sum_score s hs f]
  change (∑ _ ∈ posGroup s f, a.c₁) + a.c₂ * (∑ x ∈ posGroup s f, f x) + _ = _
  rw [Finset.sum_const,nsmul_eq_mul,meanU_sum]
  rw [mul_comm _ a.c₁]
  rfl

theorem deep_sum {a : Coeff} (hc : a.c₃ ≤ 0) (s : Finset X) (hs : s.card ≤ 24)
    (f : X → ℝ) {d : ℝ} (hd : 2 ≤ d) (hf : ∀ x ∈ s, f x ≤ 2-d) :
    -(if d < 4 then 4048*a.c₆ else 0) ≤ a.short d + ∑ x ∈ s, a.long (f x) := by
  let M := a.c₃ * max 0 (5-d)
  have h₀ : M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (le_max_left _ _)
  have h₁ : ∑ _x ∈ s, M ≤ ∑ x ∈ s, a.long (f x) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hle : f x ≤ 0 := by linarith [hf x hx]
    rw [long, if_neg (not_lt.mpr hle), max_eq_left hle, mul_zero, zero_add, zero_add]
    exact mul_le_mul_of_nonpos_left ((show 3+f x ≤ 5-d by linarith [hf x hx]).trans
      (le_max_right _ _)) hc
  rw [Finset.sum_const,nsmul_eq_mul] at h₁
  have h₂ := mul_le_mul_of_nonpos_right (show (s.card : ℝ) ≤ 24 by exact_mod_cast hs) h₀
  rw [short, if_neg (not_lt.mpr hd)]
  unfold M at *
  linarith

end Coeff


end
end Leech24.Switch
