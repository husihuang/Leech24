import Leech24.TaylorJet

/-!
# Uniform error of the truncated exponential polynomial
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

def poly (v u : ℂ) (k m : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range m, term v u (k+i)*(t:ℂ)^i

theorem poly_succ (m : ℕ) : poly v u k (m+1) t =
    term v u k + (t:ℂ)*poly v u (k+1) m t := by
  rw [poly,Finset.sum_range_succ',poly,Finset.mul_sum,add_comm]
  simp only [add_zero,pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show k+(i+1)=k+1+i by omega,pow_succ]
  ring

theorem uniform (h : a.Has (term v u k)) (hu : u*d = p.val) (hd : 0 < d)
    (ht : ‖(t:ℂ)‖ ≤ 1) (m : ℕ) :
    ‖(scale:ℂ)*poly v u k m t - (build p d a k m).val t‖ ≤ ((build p d a k m).err:ℝ) := by
  induction m generalizing k a with
  | zero => simp [poly,build,val,Code.series]; rfl
  | succ m ih =>
    rw [poly_succ,val_succ,mul_add,mul_left_comm (scale:ℂ) (t:ℂ),add_sub_add_comm,← mul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_mul,build,Int.cast_add]
    apply add_le_add h
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) ht)
    exact ih (step_ok h hu hd)

theorem poly_zero (v u : ℂ) (t : ℝ) (m : ℕ) :
    poly v u 0 m t = v*∑ i ∈ Finset.range m, (u*(t:ℂ))^i/i.factorial := by
  rw [poly,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term,zero_add,mul_pow]
  ring

end Jet

end
end Leech24.Enclose
