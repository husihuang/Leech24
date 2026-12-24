import Leech24.SignedSection

/-!
# The missing second moment and all powers through seven in the first section
-/
namespace Leech24.Sections
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Rigidity Finset
open scoped InnerProductSpace
variable {w u v z : Space} {j : ℝ} {k n t : ℕ}

theorem cut4_2 (hw : w ∈ Standard.Λ) (hq : q w = 4) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 0 w z * ⟪z,v⟫^2) =
      (93150/196560)*(4/23)*q v := by
  have he : mean4 (fun z => selectDot 0 w z * ⟪z,v⟫^2) =
      (4/4) * M w v (2*0) (2*1) +
      (-5/4) * M w v (2*1) (2*1) +
      (1/4) * M w v (2*2) (2*1) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    rcases case_four hz hw hq ho with ⟨k,he,hl,hu⟩|⟨he|he,hz⟩
    · interval_cases k <;> norm_num [selectDot,transverse,he] <;> ring
    all_goals norm_num [selectDot,he,hz]
  rw [he,M_even ho hq 0 1 (by decide),
    M_even ho hq 1 1 (by decide),
    M_even ho hq 2 1 (by decide)]
  norm_num [mixedConst,radialCoeff]
  ring


def EqualPowers (w : Space) (j : ℝ) (t : ℕ) : Prop :=
  ∀ k ≤ t, ∀ u v : Space, ⟪u,w⟫ = 0 → ⟪v,w⟫ = 0 → q u = q v →
    moment w j u k = moment w j v k

theorem equal_four (hw : w ∈ Standard.Λ) (hq : q w = 4) :
    EqualPowers w 0 7 := by
  intro k hk u v hu hv he
  rcases Nat.even_or_odd k with h|h
  · apply (div_left_inj' (by norm_num : (196560:ℝ) ≠ 0)).mp
    rw [← orthogonal_cut,← orthogonal_cut]
    obtain ⟨i,rfl⟩ := h
    have hi : i ≤ 3 := by omega
    interval_cases i
    · rw [cut4_0 hw hq hu,cut4_0 hw hq hv]
    · rw [cut4_2 hw hq hu,cut4_2 hw hq hv,he]
    · rw [cut4_4 hw hq hu,cut4_4 hw hq hv,he]
    · rw [cut4_6 hw hq hu,cut4_6 hw hq hv,he]
  rw [orthogonal_odd _ _ h,orthogonal_odd _ _ h]

end
end Leech24.Sections
