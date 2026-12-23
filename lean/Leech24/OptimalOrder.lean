import Leech24.StretchDistance

/-!
# Optimal order of stability in every neighborhood
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}


open Frame.Shell Extraction Rigidity

open ExteriorBounds
variable {t : ℝ}

variable {α C ε : ℝ}

/-- Shrink the parameter until the putative superlinear upper bound is too small. -/
theorem power_cut (hα : 1 < α) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 5/10000000 ∧ 2*t ≤ ε ∧ C*(2*t)^α < t := by
  let k := C*(2:ℝ)^α
  have hk : 0 ≤ k := by unfold k; positivity
  let b := 1/(k+1)
  have hb : 0 < b := by unfold b; positivity
  let t := min (min (5/10000000) (ε/2)) (b^((α-1)⁻¹))
  have ht : 0 < t := by unfold t; positivity
  have hu := min_le_left (min (5/10000000) (ε/2)) (b^((α-1)⁻¹))
  have hm : t ≤ min (5/10000000) (ε/2) := hu
  have h₁ : t ≤ 5/10000000 := hm.trans (min_le_left _ _)
  have h₂ : t ≤ ε/2 := hm.trans (min_le_right _ _)
  refine ⟨t,ht,h₁,by linarith only [h₂],?_⟩
  have he : 0 < α-1 := sub_pos.mpr hα
  have hn : t^(α-1) ≤ b := by
    calc
      _ ≤ (b^((α-1)⁻¹))^(α-1) := Real.rpow_le_rpow ht.le (min_le_right _ _) he.le
      _ = b := by rw [← Real.rpow_mul hb.le,inv_mul_cancel₀ he.ne',Real.rpow_one]
  have ha : k*b < 1 := by
    unfold b; rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; linarith
  have hh : t^α = t^(α-1)*t := by
    calc
      _ = t ^ ((α-1)+1) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add ht,Real.rpow_one]
  rw [Real.mul_rpow (by norm_num) ht.le,hh,← mul_assoc,← mul_assoc]
  exact mul_lt_of_lt_one_left ht ((mul_le_mul_of_nonneg_left hn hk).trans_lt ha)

theorem optimal_order (hα : 1 < α) (C : ℝ) (hε : 0 < ε) :
    ∃ P : Space ≃L[ℝ] Space,
      packingRadius (deform P) = 1 ∧
      0 < coveringRadius (deform P)^2-2 ∧ coveringRadius (deform P)^2-2 ≤ ε ∧
      coveringRadius (deform P)^2 ≤ 2+1/1000000 ∧
      C * (coveringRadius (deform P)^2-2)^α < delta (deform P) := by
  obtain ⟨t,ht,hu,he,hv⟩ := power_cut hα (abs_nonneg C) hε
  obtain ⟨P,_,hr,hd,hl,hh⟩ := sharp_family ht hu
  have hp : 0 < coveringRadius (deform P)^2-2 := by linarith only [hl,ht]
  refine ⟨P,hr,hp,hh.trans he,by linarith only [hu,hh],?_⟩
  rw [hd]
  exact lt_of_le_of_lt (mul_le_mul (le_abs_self _) (Real.rpow_le_rpow hp.le hh
    (by linarith only [hα])) (Real.rpow_nonneg hp.le _) (abs_nonneg C)) hv

end
end Leech24.Stability
