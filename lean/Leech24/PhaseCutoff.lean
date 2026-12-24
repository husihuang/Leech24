import Leech24.PhaseDecay

/-!
# Absolute convergence and the error outside minus four through four
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

def finiteSum (f : ℤ → ℂ) :=
  (∑ i ∈ range 5, f i) + ∑ i ∈ range 4, f (-(i+1:ℤ))

def oneSum (t : Test) (j l : ℕ) (n : ℤ) := ∑' m, scalar t j l n m

theorem half_bound (f : ℕ → ℂ) (k : ℕ) (h : ∀ i, ‖f (i+k)‖ ≤ tail i) :
    ∃ a : ℂ, HasSum f (a + ∑ i ∈ range k, f i) ∧ ‖a‖ ≤ 2/10^12 := by
  have hs : Summable (fun i => f (i+k)) := tail_sum.summable.of_norm_bounded h
  exact ⟨_,(hasSum_nat_add_iff k).mp hs.hasSum,hs.hasSum.norm_le_of_bounded tail_sum h⟩

theorem cutoff (t : Test) (j : ℕ) {l : ℕ} {n : ℤ}
    (hl : 7 ≤ l) (hn : -12 ≤ n ∧ n ≤ 12) :
    HasSum (scalar t j l n) (oneSum t j l n) ∧
    ‖oneSum t j l n - finiteSum (scalar t j l n)‖ ≤ 4/10^12 := by
  let f := scalar t j l n
  obtain ⟨a,ha,h₁⟩ := half_bound (fun i => f i) 5 (by
    intro i
    exact scalar_tail t j hl hn (Or.inl (by push_cast;rfl)))
  obtain ⟨b,hb,h₂⟩ := half_bound (fun i : ℕ => f (-(i+1:ℤ))) 4 (by
    intro i
    exact scalar_tail t j hl hn (Or.inr (by push_cast;ring)))
  have hh := HasSum.of_nat_of_neg_add_one (f := f) ha hb
  have he : oneSum t j l n = (a+b)+finiteSum f := hh.tsum_eq.trans (by
    unfold finiteSum
    abel)
  refine ⟨hh.summable.hasSum,?_⟩
  rw [he,show scalar t j l n = f by rfl,add_sub_cancel_right]
  exact (norm_add_le a b).trans (by linarith only [h₁,h₂])

end
end Leech24.PhaseTest
