import Leech24.ElementaryTests

/-!
# An unconditional preliminary density bound for every competitor
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
open Code Laguerre Intermediate Extraction Frame

namespace Elementary
variable {w u v : List ℤ} {r : ℤ}

theorem at_origin (h : check0 w = true) :
    0 < (blend 0 (twist 0 w)).eval 0 ∧
    (blend 0 w).eval 0 < (1005699/1000000:ℝ) * (blend 0 (twist 0 w)).eval 0 := by
  rw [Laguerre_at_zero,Laguerre_at_zero]
  simp only [check0,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨Int.cast_pos.mpr h.1,?_⟩
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
  exact_mod_cast h.2

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

theorem sound (hP : checkP r w u = true) (hH : checkH r w v = true) (h₀ : check0 w = true)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    rho L < 1005699/1000000 :=
  (blend_paired 0 w).upper L hm hc (dual_sign hH) (at_origin h₀).1
    (primal_sign hP) (at_origin h₀).2

theorem density_upper (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    rho L < 1005699/1000000 :=
  sound onLeft onRight atZero hm hc

end Elementary

end
end Leech24.Cert
