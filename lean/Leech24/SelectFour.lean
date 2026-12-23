import Leech24.SectionQ4
import Leech24.SectionHit

/-!
# A direction in the orthogonal section of a minimal vector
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

theorem first_neg (hz : x ∈ shell4) : -x ∈ shell4 := by
  obtain ⟨hl,hq⟩ := mem_sphere.mp hz
  exact mem_sphere.mpr ⟨Standard.Λ.neg_mem hl,by rwa [q_neg]⟩

theorem hit_signed {a : ℝ} (hz : x ∈ shell4) (hs : 0 < selectDot a w x)
    (ht : A ≤ transverse w v x) :
    ∃ y ∈ shell4, ⟪y,w⟫ = a ∧ A ≤ -a*⟪y,v⟫ := by
  unfold transverse at ht
  rcases select_hit hs with he|he
  · rw [he] at ht
    exact ⟨x,hz,he,ht⟩
  rw [he] at ht
  exact ⟨-x,first_neg hz,by rw [inner_neg_left,he,neg_neg],by rw [inner_neg_left]; linarith⟩

theorem right_angle (hw : w ∈ Standard.Λ) (hq : q w = 4) :
    ∃ z ∈ shell4, ⟪z,w⟫ = 0 := by
  have hc := cut4_0 hw hq (v := 0) (by simp)
  simp only [pow_zero,mul_one] at hc
  obtain ⟨z,hz,hs⟩ := mean4_hit (show 0 < mean4 (selectDot 0 w) by rw [hc]; norm_num)
  exact ⟨z,hz,by simpa using select_hit hs⟩

theorem four_projection (hw : w ∈ Standard.Λ) (hq : q w = 4)
    (ho : ⟪v,w⟫ = 0) (ht : A^2 < 20/27*q v) :
    ∃ z ∈ shell4, ⟪z,w⟫ = 0 ∧ A < ⟪z,v⟫ := by
  have hp : 0 < q v := by nlinarith
  have he : A^2 * mean4 (fun z => selectDot 0 w z * ⟪z,v⟫^4) <
      mean4 (fun z => selectDot 0 w z * ⟪z,v⟫^6) := by
    rw [cut4_4 hw hq ho,cut4_6 hw hq ho]
    linarith only [mul_lt_mul_of_pos_right ht (pow_pos hp 2)]
  obtain ⟨z,hz,hs,hg⟩ := hit_fourth (g := fun z => ⟪z,v⟫)
    (fun z _ => select_nonneg 0 w z) he
  have hh : ⟪z,w⟫ = 0 := by simpa using select_hit hs
  rcases lt_abs.mp hg with hu|hu
  · exact ⟨z,hz,hh,hu⟩
  exact ⟨-z,first_neg hz,by simp [inner_neg_left,hh],by rwa [inner_neg_left]⟩

end
end Leech24.Rigidity
