import Leech24.PhaseIdentities

/-!
# A strict triangle inequality for an absolutely summable series
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

theorem strict_triangle {Y : Type} {f : Y → ℂ} {s : ℂ}
    (h : HasSum f s) (i j : Y) (hi : f i ≠ 0) (he : f i = -f j) :
    ‖s‖ < ∑' y, ‖f y‖ := by
  let σ : Y ≃ Y := Equiv.swap i j
  have hh := h.add (σ.hasSum_iff.mpr h)
  have hb := h.summable.norm.hasSum
  have hc := hb.add (σ.hasSum_iff.mpr hb)
  have hd : ‖s+s‖ < (∑' y, ‖f y‖) + (∑' y, ‖f y‖) := by
    rw [← hh.tsum_eq,← hc.tsum_eq]
    refine (norm_tsum_le_tsum_norm hh.summable.norm).trans_lt ?_
    refine Summable.tsum_lt_tsum (i := i) (fun y => norm_add_le _ _) ?_
      hh.summable.norm hc.summable
    have hm : 0 < ‖f i‖ := norm_pos_iff.mpr hi
    change ‖f i + f (Equiv.swap i j i)‖ < ‖f i‖ + ‖f (Equiv.swap i j i)‖
    rw [Equiv.swap_apply_left,show f i + f j = 0 by rw [he,neg_add_cancel],norm_zero]
    exact add_pos_of_pos_of_nonneg hm (norm_nonneg _)
  rw [← two_mul,norm_mul,Complex.norm_ofNat] at hd
  linarith

end
end Leech24.PhaseTest
