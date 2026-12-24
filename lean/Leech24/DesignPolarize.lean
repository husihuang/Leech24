import Leech24.DesignPower
import Mathlib.Algebra.Polynomial.Roots

/-!
# Algebraic polarization of the surface identities
-/
namespace Leech24.Design
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Shell Rigidity MeasureTheory
open scoped InnerProductSpace
variable {v w : Space} {f g : Space → ℝ} {n k : ℕ}

open Finset

def balance (f : Space → ℝ) := integrate f - area * avg f

theorem balance_mul (a : ℝ) (f : Space → ℝ) : balance (fun x => a*f x) = a*balance f := by
  rw [balance,integrate_mul,avg_mul,balance]
  ring

theorem balance_sum {ι : Type*} (s : Finset ι) (u : ι → Space → ℝ)
    (hc : ∀ i ∈ s, Continuous (u i)) :
    balance (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, balance (u i) := by
  simp only [balance,integrate_sum _ _ hc,avg_sum,mul_sum,sum_sub_distrib]

open Polynomial in
theorem linear_coefficient (a : ℕ → ℝ) (h : ∀ t : ℝ, (∑ i ∈ range (k+2), t^i * a i) = 0) :
    a 1 = 0 := by
  have he : (∑ i ∈ range (k+2), C (a i) * X^i : ℝ[X]) = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_finset_sum,eval_zero]
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    simpa only [mul_comm] using h t
  have hc := congrArg (fun p : ℝ[X] => p.coeff 1) he
  simpa only [finset_sum_coeff,coeff_zero,coeff_C_mul_X_pow,sum_ite_eq,mem_range,
    if_pos (show 1 < k+2 by omega)] using hc

def term (f : Space → ℝ) (v w : Space) (n j : ℕ) (x : Space) : ℝ :=
  (n.choose j:ℝ) * (f x * ⟪x,w⟫^j * ⟪x,v⟫^(n-j))

theorem expand (f : Space → ℝ) (v w : Space) (n : ℕ) (t : ℝ) :
    (fun x => f x * ⟪x,t • w + v⟫^n) =
      fun x => ∑ j ∈ range (n+1), t^j * term f v w n j x := by
  funext x
  rw [inner_add_right,real_inner_smul_right,add_pow,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold term
  ring

/-- Only finite linear combinations of continuous functions are integrated. -/
theorem polarize (hf : Continuous f)
    (hh : ∀ v, balance (fun x => f x * ⟪x,v⟫^(k+1)) = 0) (w v : Space) :
    balance (fun x => f x * ⟪x,w⟫ * ⟪x,v⟫^k) = 0 := by
  have ht : balance (term f v w (k+1) 1) = 0 := by
    apply linear_coefficient (k := k) (fun j => balance (term f v w (k+1) j))
    intro t
    have hc (j : ℕ) (_ : j ∈ range (k+2)) :
        Continuous (fun x => t^j * term f v w (k+1) j x) := by unfold term;fun_prop
    have he := hh (t • w + v)
    rw [expand,balance_sum _ _ hc] at he
    simpa only [balance_mul] using he
  have he : term f v w (k+1) 1 =
      fun x => ((k+1:ℕ):ℝ) * (f x * ⟪x,w⟫ * ⟪x,v⟫^k) := by
    funext x
    simp [term]
  rw [he,balance_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

end
end Leech24.Design
