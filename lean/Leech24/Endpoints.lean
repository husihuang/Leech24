import Leech24.RadialCosts

/-!
# The finite test for (8)

The prism is covered by five tetrahedra. Every interior value is
an explicit nonnegative linear combination of four corner values.
Degenerate slices at u = 0 are included without any division by u.
-/
namespace Leech24.Switch
noncomputable section
open scoped Classical

variable {X : Type*} {A B : Finset X} {k m n z : ℕ} {f : X → ℝ} {u v : ℝ}

namespace Coeff
variable {a : Coeff} {d : ℝ}

def plain (a : Coeff) (n : ℕ) (d u v w₁ w₂ w₃ : ℝ) :=
  a.c₁*n + a.c₂*(n*u) + a.c₃*(72+n*u-((24-n : ℕ) : ℝ)*v) + a.c₄ + a.c₅*(2-d)
    - a.c₆*(C n 4 + C n 1*C (24-n) 3*w₁ + C n 2*C (24-n) 2*w₂ + C n 3*C (24-n) 1*w₃)

theorem test_plain (a : Coeff) (n : ℕ) (d u v : ℝ) :
    a.test n d u v = a.plain n d u v (max 0 (u-3*v)) (max 0 (u-v)) (max 0 (u-v/3)) := by
  unfold test plain Q mix
  norm_num
  simp only [show (1 : ℝ)/3*v = v/3 by ring, true_or]

structure Corners (a : Coeff) (n : ℕ) : Prop where
  base : 0 ≤ a.test n 1 0 0
  b : 0 ≤ a.test n 2 0 0
  p : 0 ≤ a.test n 1 1 0
  q : 0 ≤ a.test n 1 1 (1/3)
  r : 0 ≤ a.test n 1 1 1
  s : 0 ≤ a.test n 1 1 3
  j : 0 ≤ a.test n 1 0 3
  k : 0 ≤ a.test n 2 0 3

set_option maxHeartbeats 800000 in
theorem from_corners (h : a.Corners n) (hd : 1 ≤ d) (_hd' : d ≤ 2)
    (hu : 0 ≤ u) (hu' : u ≤ 2-d) (hv : 0 ≤ v) (hv' : v ≤ 3) :
    0 ≤ a.test n d u v := by
  by_cases h0 : v ≤ u/3
  · have he : a.test n d u v =
        (2-d-u) * a.test n 1 0 0 +
        (d-1) * a.test n 2 0 0 +
        (u-3*v) * a.test n 1 1 0 +
        (3*v) * a.test n 1 1 (1/3) := by
      simp only [test_plain]
      rw [max_eq_right (by linarith : 0 ≤ u-3*v),
        max_eq_right (by linarith : 0 ≤ u-v),
        max_eq_right (by linarith : 0 ≤ u-v/3)]
      norm_num
      unfold plain
      ring
    rw [he]
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by linarith) h.base)
      (mul_nonneg (by linarith) h.b))
      (mul_nonneg (by linarith) h.p))
      (mul_nonneg (by linarith) h.q)
  by_cases h1 : v ≤ u
  · have he : a.test n d u v =
        (2-d-u) * a.test n 1 0 0 +
        (d-1) * a.test n 2 0 0 +
        (3*(u-v)/2) * a.test n 1 1 (1/3) +
        ((3*v-u)/2) * a.test n 1 1 1 := by
      simp only [test_plain]
      rw [max_eq_left (by linarith : u-3*v ≤ 0),
        max_eq_right (by linarith : 0 ≤ u-v),
        max_eq_right (by linarith : 0 ≤ u-v/3)]
      norm_num
      unfold plain
      ring
    rw [he]
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by linarith) h.base)
      (mul_nonneg (by linarith) h.b))
      (mul_nonneg (by linarith) h.q))
      (mul_nonneg (by linarith) h.r)
  by_cases h2 : v ≤ 3*u
  · have he : a.test n d u v =
        (2-d-u) * a.test n 1 0 0 +
        (d-1) * a.test n 2 0 0 +
        ((3*u-v)/2) * a.test n 1 1 1 +
        ((v-u)/2) * a.test n 1 1 3 := by
      simp only [test_plain]
      rw [max_eq_left (by linarith : u-3*v ≤ 0),
        max_eq_left (by linarith : u-v ≤ 0),
        max_eq_right (by linarith : 0 ≤ u-v/3)]
      norm_num
      unfold plain
      ring
    rw [he]
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by linarith) h.base)
      (mul_nonneg (by linarith) h.b))
      (mul_nonneg (by linarith) h.r))
      (mul_nonneg (by linarith) h.s)
  by_cases h3 : v/3-u ≤ d-1
  · have he : a.test n d u v =
        (2-d-u) * a.test n 1 0 0 +
        (d-1+u-v/3) * a.test n 2 0 0 +
        (v/3-u) * a.test n 2 0 3 +
        (u) * a.test n 1 1 3 := by
      simp only [test_plain]
      rw [max_eq_left (by linarith : u-3*v ≤ 0),
        max_eq_left (by linarith : u-v ≤ 0),
        max_eq_left (by linarith : u-v/3 ≤ 0)]
      norm_num
      unfold plain
      ring
    rw [he]
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by linarith) h.base)
      (mul_nonneg (by linarith) h.b))
      (mul_nonneg (by linarith) h.k))
      (mul_nonneg (by linarith) h.s)
  · have he : a.test n d u v =
        (v/3-u-d+1) * a.test n 1 0 3 +
        (d-1) * a.test n 2 0 3 +
        (1-v/3) * a.test n 1 0 0 +
        (u) * a.test n 1 1 3 := by
      simp only [test_plain]
      rw [max_eq_left (by linarith : u-3*v ≤ 0),
        max_eq_left (by linarith : u-v ≤ 0),
        max_eq_left (by linarith : u-v/3 ≤ 0)]
      norm_num
      unfold plain
      ring
    rw [he]
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by linarith) h.j)
      (mul_nonneg (by linarith) h.k))
      (mul_nonneg (by linarith) h.base))
      (mul_nonneg (by linarith) h.s)

theorem valid_of_finite (ha : a.c₃ ≤ 0) (hb : a.c₆ ≤ 0)
    (h : ∀ n : ℕ, n ≤ 24 → a.Corners n) : a.Valid :=
  ⟨ha,hb,fun n hn _ _ _ => from_corners (h n hn)⟩

end Coeff


end
end Leech24.Switch
