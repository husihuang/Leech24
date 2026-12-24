import Leech24.FramePenalty

/-!
# Completing the square for any lower bound on the second statistic
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset
variable {s r X Y Z Z' z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

def coefficient (X z : ℝ) := X/2 + extra z

def firstPart (X Y z s : ℝ) :=
  (Y-s*X)^2/2 - s^2*X^2 + 4*s*coefficient X z*(1+s*coefficient X z) +
    (74/100)*(74/100-2) + extra z*(z-s)*(2*Y+X*(z+s))

def argument (X Y Z z s : ℝ) := proj X Y Z s - 2*s*coefficient X z

def remainder14 (X Y Z z s : ℝ) :=
  firstPart X Y z s - max (argument X Y Z z s) 0 ^ 2

theorem complete14 (X Y Z z : ℝ) (hs : 0 < s) :
    firstPart X Y z s =
    energy X Y Z z - 2*(2*s*coefficient X z)*proj X Y Z s +
      (2*s*coefficient X z)^2 := by
  unfold firstPart coefficient energy proj
  field_simp
  ring

/-- The lower bound Z' can be negative. -/
theorem equation14 (hs : 0 < s) (hx : 0 ≤ X) (hz : 0 ≤ z) (hZ : Z' ≤ Z)
    (he : ∀ r : ℝ, 0 ≤ r → 2*r*proj X Y Z s - r^2 ≤ energy X Y Z z) :
    0 ≤ remainder14 X Y Z' z s := by
  let a := 2*s*coefficient X z
  let b := max (argument X Y Z' z s) 0
  have ha : 0 ≤ a := by
    have hp := extra_pos hz
    unfold a coefficient
    positivity
  have hb : 0 ≤ b := le_max_right _ _
  have hu : proj X Y Z' s ≤ proj X Y Z s := by
    unfold proj
    gcongr
  have hm : b^2 ≤ b*(proj X Y Z s-a) := by
    unfold b argument
    rcases le_total (proj X Y Z' s - a) 0 with h|h
    · rw [max_eq_right h];simp
    rw [max_eq_left h,sq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hu a) h
  rw [remainder14,complete14 X Y Z z hs]
  change 0 ≤ energy X Y Z z - 2*a*proj X Y Z s + a^2 - b^2
  linarith only [hm,he (a+b) (add_nonneg ha hb)]

end
end Leech24.Extraction
