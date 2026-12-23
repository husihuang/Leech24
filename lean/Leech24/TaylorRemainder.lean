import Leech24.JetNorm
import Mathlib.Analysis.Complex.Exponential

/-!
# A fixed-point bound for the exponential remainder
-/
namespace Leech24.Enclose
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Complex (I)
open Cert
variable {x y n d e : ℤ} {z u v : ℂ} {t : ℝ}

variable {p : Z} {a b : Ball} {k m : ℕ}

namespace Jet

def tail (b : Ball) (n : ℤ) := (b.upper*n^49*2)/(Nat.factorial 49 : ℤ) + 1

theorem tail_ok (h : b.Has v) (hu : ‖u‖ ≤ (n:ℝ)) (hn : n ≤ 4)
    (ht : ‖(t:ℂ)‖ ≤ 1) :
    ‖(scale:ℂ)*(v*Complex.exp (u*t)) - (scale:ℂ)*poly v u 0 49 t‖ ≤ (tail b n:ℝ) := by
  have hv : ‖u*(t:ℂ)‖ ≤ (n:ℝ) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans hu
  have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  have hx : ‖u*(t:ℂ)‖ / ((49:ℕ).succ:ℝ) ≤ 1/2 := by norm_num at hv ⊢; linarith only [hv,hn']
  have he := Complex.exp_bound' hx
  rw [poly_zero,← mul_sub,← mul_sub,← mul_assoc,norm_mul]
  apply le_trans (mul_le_mul h.abs he (norm_nonneg _) ((norm_nonneg _).trans h.abs))
  have hf : 0 < (Nat.factorial 49:ℝ) := by exact_mod_cast Nat.factorial_pos 49
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv 49) hf.le)
      (by norm_num : (0:ℝ) ≤ 2)) ((norm_nonneg _).trans h.abs))
  rw [div_mul_eq_mul_div,mul_div_assoc',← mul_assoc,div_le_iff₀ hf]
  have hq := Int.lt_ediv_add_one_mul_self (b.upper*n^49*2) (show 0 < (Nat.factorial 49:ℤ) from
    Int.natCast_pos.mpr (Nat.factorial_pos 49))
  unfold tail
  exact_mod_cast hq.le

end Jet

end
end Leech24.Enclose
