import Leech24.Endpoints

/-!
# Checking all eight corners in each of the twenty-five slices
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Switch
structure Transfer where
  c₁ : ℚ
  c₂ : ℚ
  c₃ : ℚ
  c₄ : ℚ
  c₅ : ℚ
  c₆ : ℚ

namespace Transfer
variable {a : Transfer}

def coeff (a : Transfer) : Coeff := ⟨a.c₁,a.c₂,a.c₃,a.c₄,a.c₅,a.c₆⟩

def num (n k : ℕ) : ℚ := n.choose k

def atCorner (a : Transfer) (n : ℕ) (d u v : ℚ) :=
  a.c₁*n + a.c₂*(n*u) + a.c₃*(72+n*u-((24-n:ℕ):ℚ)*v) + a.c₄ + a.c₅*(2-d)
    - a.c₆*(num n 4 + num n 1*num (24-n) 3*max 0 (u-3*v)
      + num n 2*num (24-n) 2*max 0 (u-v) + num n 3*num (24-n) 1*max 0 (u-v/3))

def corners (a : Transfer) (n : ℕ) :=
  decide (0 ≤ a.atCorner n 1 0 0) && decide (0 ≤ a.atCorner n 2 0 0) &&
  decide (0 ≤ a.atCorner n 1 1 0) && decide (0 ≤ a.atCorner n 1 1 (1/3)) &&
  decide (0 ≤ a.atCorner n 1 1 1) && decide (0 ≤ a.atCorner n 1 1 3) &&
  decide (0 ≤ a.atCorner n 1 0 3) && decide (0 ≤ a.atCorner n 2 0 3)

def test (a : Transfer) :=
  decide (a.c₃ ≤ 0) && decide (a.c₆ ≤ 0) && (List.range 25).all a.corners

theorem real_corner (a : Transfer) (n : ℕ) (d u v : ℚ) :
    (a.atCorner n d u v:ℝ) = a.coeff.test n d u v := by
  rw [Coeff.test_plain]
  simp [atCorner,coeff,Coeff.plain,Switch.C,num]

theorem at_nonneg {n : ℕ} {d u v : ℚ} (h : 0 ≤ a.atCorner n d u v) :
    0 ≤ a.coeff.test n d u v := by
  rw [← real_corner]
  exact_mod_cast h

theorem valid (h : a.test = true) : a.coeff.Valid := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  refine Coeff.valid_of_finite (by simp [coeff,h.1.1]) (by simp [coeff,h.1.2]) ?_
  intro n hn
  have ht := h.2 n (by omega)
  simp only [corners,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩
  constructor
  · simpa using at_nonneg h1
  · simpa using at_nonneg h2
  · simpa using at_nonneg h3
  · simpa using at_nonneg h4
  · simpa using at_nonneg h5
  · simpa using at_nonneg h6
  · simpa using at_nonneg h7
  · simpa using at_nonneg h8

end Transfer
end
end Leech24.Radial
