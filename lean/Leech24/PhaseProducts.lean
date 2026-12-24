import Leech24.PhaseAverage

/-!
# Summing products and projecting onto the even grid
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

theorem has_pair {Y T : Type} {f : Y → ℂ} {g : T → ℂ} {s t : ℂ}
    (h : HasSum f s) (k : HasSum g t) :
    HasSum (fun z : Y × T => f z.1 * g z.2) (s*t) := by
  exact h.mul k (summable_mul_of_summable_norm (f := f) (g := g)
    h.summable.norm k.summable.norm)

theorem rectangular {n : ℕ} (f : Fin n → ℤ → ℂ) (a : Fin n → ℂ)
    (hf : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun u : Fin n → ℤ => ∏ i, f i (u i)) (∏ i, a i) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hh := ih (fun i => f i.succ) (fun i => a i.succ) (fun i => hf _)
    have hs := has_pair (hf 0) hh
    rw [Fin.prod_univ_succ,← (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).hasSum_iff]
    refine hs.congr_fun fun y => ?_
    simp only [Function.comp_apply,Fin.prod_univ_succ,Fin.consEquiv_apply,
      Fin.cons_zero,Fin.cons_succ]

def evenGrid : {v : ZVec // 2 ∣ tot v} ≃ grid where
  toFun v := ⟨iv v.val,(iv_grid _).mpr v.property⟩
  invFun w := ⟨(grid_iff.mp w.property).choose,(grid_iff.mp w.property).choose_spec.2⟩
  left_inv v := Subtype.ext (iv_injective (grid_iff.mp
    ((iv_grid _).mpr v.property)).choose_spec.1.symm)
  right_inv w := Subtype.ext (grid_iff.mp w.property).choose_spec.1.symm

theorem parity_filter (z : ℤ) :
    1 + phase ((z:ℝ)/2) = if 2 ∣ z then 2 else 0 := by
  split
  · next h =>
    obtain ⟨n,rfl⟩ := h
    rw [phase_eq_one.mpr (show integral _ from ⟨n,by push_cast;ring⟩)]
    norm_num
  next h =>
    have he : z = 2*(z/2)+1 := by omega
    have ho : phase ((z:ℝ)/2) = phase (1/2) := by
      apply phase_period
      refine ⟨z/2,?_⟩
      have hc : (z:ℝ) = 2*((z/2:ℤ):ℝ)+1 := by exact_mod_cast he
      linarith
    rw [ho,phase,show ((1/2:ℝ):ℂ)*(2*pi*I) = pi*I by push_cast;ring,
      Complex.exp_pi_mul_I]
    ring

theorem parity_sum (g : Space → ℂ) {s t : ℂ}
    (hs : HasSum (fun v : ZVec => g (iv v)) s)
    (ht : HasSum (fun v : ZVec => phase ((tot v:ℝ)/2) * g (iv v)) t) :
    HasSum (fun u : grid => g u.val) ((s+t)/2) := by
  rw [← evenGrid.hasSum_iff]
  let S : Set ZVec := {v | 2 ∣ tot v}
  change HasSum ((fun v : ZVec => g (iv v)) ∘ ((↑) : S → ZVec)) _
  rw [hasSum_subtype_iff_indicator]
  refine ((hs.add ht).div_const 2).congr_fun fun v => ?_
  simp only [Set.indicator,S,Set.mem_setOf_eq]
  rw [← one_add_mul,parity_filter]
  split <;> ring

end
end Leech24.PhaseTest
