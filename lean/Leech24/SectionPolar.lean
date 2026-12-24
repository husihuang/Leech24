import Leech24.SectionPower
import Leech24.DesignPolarize

/-!
# Polarization for the three sections
-/
namespace Leech24.Sections
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open MeasureTheory
open scoped InnerProductSpace
variable {v w : E} {f g : E → ℝ} {n k t : ℕ} {S : Finset E}

open Finset

def term (f : E → ℝ) (v w : E) (n j : ℕ) (x : E) : ℝ :=
  (n.choose j:ℝ) * (f x * ⟪x,w⟫^j * ⟪x,v⟫^(n-j))

theorem expand (f : E → ℝ) (v w : E) (n : ℕ) (t : ℝ) :
    (fun x => f x * ⟪x,t • w + v⟫^n) =
      fun x => ∑ j ∈ range (n+1), t^j * term f v w n j x := by
  funext x
  rw [inner_add_right,real_inner_smul_right,add_pow,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold term
  ring

/-- Only finite linear combinations of continuous functions are integrated. -/
theorem polarize (hf : Continuous f)
    (hh : ∀ v, balance S (fun x => f x * ⟪x,v⟫^(k+1)) = 0) (w v : E) :
    balance S (fun x => f x * ⟪x,w⟫ * ⟪x,v⟫^k) = 0 := by
  have ht : balance S (term f v w (k+1) 1) = 0 := by
    apply Design.linear_coefficient (k := k) (fun j => balance S (term f v w (k+1) j))
    intro t
    have hc (j : ℕ) (_ : j ∈ range (k+2)) :
        Continuous (fun x => t^j * term f v w (k+1) j x) := by unfold term;fun_prop
    have he := hh (t • w + v)
    rw [expand,balance_sum _ _ _ hc] at he
    simpa only [balance_mul] using he
  have he : term f v w (k+1) 1 =
      fun x => ((k+1:ℕ):ℝ) * (f x * ⟪x,w⟫ * ⟪x,v⟫^k) := by
    funext x
    simp [term]
  rw [he,balance_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

end
end Leech24.Sections
