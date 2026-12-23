import Leech24.AbelProfile
import Leech24.EdgeValues

/-!
# Supporting lines for the positive and negative parts of the spectrum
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

def posPart (x : ℝ) := max x 0
def negPart (x : ℝ) := max (-x) 0

theorem pos_nn (x : ℝ) : 0 ≤ posPart x := le_max_right _ _
theorem neg_nn (x : ℝ) : 0 ≤ negPart x := le_max_right _ _

theorem split_power (x : ℝ) (k : ℕ) (hk : 0 < k) :
    x^k = posPart x ^ k + (-1)^k * negPart x ^ k := by
  rcases le_total 0 x with hx | hx
  · rw [posPart,negPart,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),zero_pow hk.ne',
      mul_zero,add_zero]
  rw [posPart,negPart,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_pow hk.ne',
    zero_add,← mul_pow,neg_one_mul,neg_neg]

theorem tangent_pos (x y : ℝ) :
    (if 0 ≤ x then (1:ℝ) else 0)*(y-x) ≤ posPart y - posPart x := by
  unfold posPart
  split
  · rename_i hx
    rw [max_eq_left hx,one_mul]
    exact sub_le_sub (le_max_left _ _) le_rfl
  rename_i hx
  rw [max_eq_right (le_of_not_ge hx),zero_mul,sub_zero]
  exact le_max_right _ _

theorem tangent_neg (n : ℕ) (hn : 2 ≤ n) (ht : n ≤ 4) (x y : ℝ) :
    (-(n:ℝ)*negPart x^(n-1))*(y-x) ≤ negPart y^n - negPart x^n := by
  have ha := neg_nn x
  have hb := neg_nn y
  rcases le_total x 0 with hx|hx
  · have hh : -(y-x) ≤ negPart y - negPart x := by
      rw [show negPart x = -x from max_eq_left (neg_nonneg.mpr hx)]
      linarith [show -y ≤ negPart y from le_max_left _ _]
    calc
      _ = (n:ℝ)*negPart x^(n-1) * (-(y-x)) := by ring
      _ ≤ (n:ℝ)*negPart x^(n-1) * (negPart y - negPart x) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by
        generalize negPart y = b at *
        generalize negPart x = a at *
        interval_cases n <;> norm_num
        · nlinarith [sq_nonneg (b-a)]
        · linarith only [mul_nonneg (sq_nonneg (b-a)) (show 0 ≤ b+2*a by positivity)]
        · linarith only [mul_nonneg (sq_nonneg (b-a))
            (show 0 ≤ b^2+2*b*a+3*a^2 by positivity)]
  rw [show negPart x = 0 from max_eq_right (neg_nonpos.mpr hx),
    zero_pow (by omega : n-1 ≠ 0),zero_pow (by omega : n ≠ 0),mul_zero,zero_mul,sub_zero]
  exact pow_nonneg hb _

end
end Leech24.Rigidity
