import Leech24.RatioPower
import Leech24.SelectedSum
import Leech24.AngleCriterion

/-!
# The same truncated radial function for all fifteen comparison rows
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Angle Radial Real Extraction
variable {L : Submodule ℤ Space} {s z : ℝ}

def trimmed (s : ℝ) := if s < 8 then radialW s else 0

def mass (L : Submodule ℤ Space) := ∑' x : L, trimmed (q x.val)

theorem trimmed_nonneg (s : ℝ) : 0 ≤ trimmed s := by
  unfold trimmed; split
  · exact mul_nonneg rate_pos.le (radial_nonneg _)
  · exact le_rfl

theorem trimmed_le (s : ℝ) : trimmed s ≤ radialW s := by
  unfold trimmed; split
  · exact le_rfl
  · exact mul_nonneg rate_pos.le (radial_nonneg _)

theorem trim_sum (L : Submodule ℤ Space) [DiscreteTopology L] :
    HasSum (fun v : L => trimmed (q v.val)) (mass L) :=
  (Summable.of_nonneg_of_le (fun _ => trimmed_nonneg _) (fun _ => trimmed_le _)
    ((radial_summable L).mul_left rate)).hasSum

theorem trim_total (L : Submodule ℤ Space) [DiscreteTopology L] : mass L ≤ edgeMass L :=
  hasSum_le (fun _ => trimmed_le _) (trim_sum L) ((radial_summable L).mul_left rate).hasSum

theorem weighted_zero (s : ℝ) : weighted s 0 = 0 := by simp [weighted]

theorem weighted_eq (hl : 4 ≤ s) (hu : s ≤ 8.000004) :
    weighted s 1 = rate * √(s/2) * (fac^12/1.001 * funF ((s/4-1)/fac)) := by
  rw [weighted,edgeFactor,if_pos ⟨hl,hu⟩,funF]
  ring

theorem light_part (hl : 4 ≤ s) (ht : s/4-1 ≤ 0.84) :
    weighted s 1 ≤ trimmed s := by
  have h : s < 8 := by linarith
  have he : weight s = 1 := by simp [weight,h,show s ≠ 0 by linarith]
  rw [weighted_eq hl (by linarith),trimmed,if_pos h,radialW,radialWeight,he,one_mul,
    edgeCost,if_pos ⟨hl,h.le⟩]
  conv_rhs => rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (regularized (by linarith) ht)
    (mul_nonneg rate_pos.le (sqrt_nonneg _))

theorem heavy_part (ht : 0.84 ≤ s/4-1) (hu : s ≤ 8.000004) :
    weighted s 1 ≤ 0.0000000000001 := by
  have hl : 4 ≤ s := by linarith
  have h₁ : 0.839 ≤ (s/4-1)/fac := (le_div_iff₀ fac_pos).mpr (by unfold fac; linarith)
  have h₂ : (s/4-1)/fac ≤ 1 := (div_le_iff₀ fac_pos).mpr (by unfold fac; linarith)
  have hs : √(s/2) ≤ 2.01 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  rw [weighted_eq hl hu,mul_assoc,← mul_assoc _ (fac^12 / 1.001)]
  have hp := rate_pos
  have hf := fac_pos
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ fac^12 / 1.001))
      (tail_power h₁ h₂) (funF_nonneg (by linarith) h₂) (by positivity)) hp.le)
  norm_num [rate,fac]

theorem weight_compare (hl : 4 ≤ s) (hz : z = 0 ∨ z = 1) :
    weighted s z ≤ trimmed s + 0.0000000000001 * z := by
  rcases hz with rfl|rfl
  · rw [weighted_zero,mul_zero,add_zero]; exact trimmed_nonneg _
  rcases le_total (s/4-1) 0.84 with ht|ht
  · exact (light_part hl ht).trans (le_add_of_nonneg_right (by norm_num))
  rcases le_or_gt s 8.000004 with hu|hu
  · linarith only [heavy_part ht hu,trimmed_nonneg s]
  · simp only [weighted,edgeFactor,if_neg (fun h : 4 ≤ s ∧ s ≤ 8.000004 => hu.not_ge h.2),mul_zero]
    linarith only [trimmed_nonneg s]

theorem edge_compare [DiscreteTopology L] [IsZLattice ℝ L] (hm : MinSq (L : Set Space) 4) :
    edgeTotal L ≤ mass L + 0.000004 := by
  have hi (v : L) : weighted (q v.val) (Selection.mark L v.val) ≤
      trimmed (q v.val) + 0.0000000000001 * Selection.mark L v.val := by
    by_cases he : v.val = 0
    · rw [he,Selection.zero,weighted_zero,mul_zero,add_zero]; exact trimmed_nonneg _
    exact weight_compare (hm _ v.property he) (Selection.mark_cases _ _)
  rw [edgeTotal_eq]
  exact (hasSum_le hi (sum_weighted L)
    ((trim_sum L).add (Selection.full_weight.mul_left _))).trans (by linarith)

end
end Leech24.Lifted
