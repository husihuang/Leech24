import Leech24.SpectralMean

/-!
# Product estimate using the arithmetic and geometric means
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}

open Real (log)

theorem product_mean {t : ℝ} (ht : 0 < t) (hr : ∀ i, 0 < r i) (a f : ℝ)
    (h : (∑ i, F a f (r i)) ≤ 24 * t) :
    (∏ i, fourth a f (r i)) ≤ t^6 := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [← Finset.prod_pow,← pow_mul]
  simp only [fourth_four (hr _) a f]
  have hi (i : Ax) : log (F a f (r i)) - log t ≤ F a f (r i)/t - 1 := by
    rw [← Real.log_div (F_pos (hr i) a f).ne' ht.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (F_pos (hr i) a f) ht)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,
    Finset.sum_const,Finset.card_univ,show Fintype.card Ax = 24 by simp [Ax],nsmul_eq_mul,
    nsmul_eq_mul,Nat.cast_ofNat] at hh
  rw [← Real.log_le_log_iff (Finset.prod_pos fun i _ => F_pos (hr i) a f) (by positivity),
    Real.log_prod _ _ (fun i _ => (F_pos (hr i) a f).ne'),Real.log_pow]
  norm_num
  linarith only [hh,(div_le_iff₀ ht).mpr h]

variable {L : Submodule ℤ Space}
  {s : ℝ} {e : Decomposition L s} {B : BCode} {d ℓ : ℕ}

theorem isotropic_product (hg : Diagonalizes e.P.toLinearMap b r) (a f : ℝ) :
    (∏ i, fourth a f (r i)) ≤ (meanCap a f (tr e.t))^6 := by
  have ht := e.data.trace_pos
  apply product_mean (by unfold meanCap F; positivity) (hg.pos e.window)
  have hh := mean_bound hg a f e.data.spread
  change (∑ i, F a f (r i)) ≤ 24 * meanCap a f (traceH (synth e.f)) at hh
  rwa [e.data.traceH] at hh

end
end Leech24.Intermediate
