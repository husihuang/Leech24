import Leech24.SectionQ6
import Leech24.SectionQ10
import Leech24.SelectFour

/-!
# The two noncentral sections and the one-sided fifth moment test
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {m j₀ : ℕ} {u : Space}

theorem ten_projection (hw : w ∈ Standard.Λ) (hq : q w = 10) (ho : ⟪v,w⟫ = 0) :
    ∃ z ∈ shell4, ⟪z,w⟫ = 3 ∧ ⟪z,v⟫ ≤ 0 := by
  have hc := cut10_0 hw hq ho
  have hm := cut10_1 hw hq ho
  simp only [pow_zero,mul_one] at hc
  simp only [pow_one] at hm
  obtain ⟨z,hz,hs,hg⟩ := mean4_zero_hit (f := selectDot 3 w) (g := transverse w v)
    (by rw [hc]; norm_num) (fun z _ => select_nonneg _ _ z) hm
  obtain ⟨y,hy,he,ht⟩ := hit_signed hz hs hg
  exact ⟨y,hy,he,by linarith⟩

theorem six_projection (hw : w ∈ Standard.Λ) (hq : q w = 6) (ho : ⟪v,w⟫ = 0)
    (ht : 0 < A → A^2 < 23/50*q v) :
    ∃ z ∈ shell4, ⟪z,w⟫ = 1 ∧ A ≤ -⟪z,v⟫ := by
  suffices ∃ z ∈ shell4, 0 < selectDot 1 w z ∧ A ≤ transverse w v z by
    obtain ⟨z,hz,hs,hg⟩ := this
    obtain ⟨y,hy,he,hu⟩ := hit_signed hz hs hg
    exact ⟨y,hy,he,by linarith⟩
  rcases le_or_gt A 0 with he|he
  · have hc := cut6_0 hw hq ho
    have hm := cut6_1 hw hq ho
    simp only [pow_zero,mul_one] at hc
    simp only [pow_one] at hm
    obtain ⟨z,hz,hs,hg⟩ := mean4_zero_hit (f := selectDot 1 w) (g := transverse w v)
      (by rw [hc]; norm_num) (fun z _ => select_nonneg _ _ z) hm
    exact ⟨z,hz,hs,he.trans hg⟩
  have hp : 0 < q v := by nlinarith [ht he]
  obtain ⟨z,hz,hs,hg⟩ := hit_fifth (f := selectDot 1 w) (g := transverse w v)
    (fun z _ => select_nonneg _ _ z) he (cut6_3 hw hq ho) (cut6_5 hw hq ho) (by
      rw [cut6_2 hw hq ho,cut6_4 hw hq ho]
      linarith only [mul_lt_mul_of_pos_right (ht he) hp])
  exact ⟨z,hz,hs,hg.le⟩

end
end Leech24.Rigidity
