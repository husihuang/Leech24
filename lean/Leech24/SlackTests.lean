import Leech24.MeanWindow
import Leech24.CycleCert7_3
import Leech24.CycleCert7_3p8
import Leech24.CycleCert7_4p9
import Leech24.CycleCert7_6p1
import Leech24.CycleCert9_10
import Leech24.TwoCertificates
import Leech24.CycleCert9_5
import Leech24.CycleCert9_6p75

/-!
# All eight extensions of the boundary test in Appendix F
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset Rigidity
variable {r n : ℕ} [NeZero n] {i j k : Fin n}
  {g f p d w : Fin n → ℝ} {B ε m : ℝ}
  {v : Turn n} {M : Mask n} {F : Form} {z : Fin n → ℤ} {X : Atlas n}
  {T : Space ≃L[ℝ] Space} {S : Strain T} {A : Hole Standard.Λ (Fin r) (Fin n)}

theorem Cert7_3.slack : Slack 7 Cert7_3.form 10 := by
  refine ⟨by norm_num,Cert7_3.boundary,Cert7_3.negative_mean,?_⟩
  intro x hx hu
  have ht : x^3 ≤ x^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hu])
  simp only [Quart.atSite,Quart.value,star,Cert7_3.form,Cert7_3.boundary]
  push_cast
  linarith only [hx,sq_nonneg x,ht,sq_nonneg (x^2)]

theorem Cert7_3p8.slack : Slack 7 Cert7_3p8.form 10 := by
  refine ⟨by norm_num,Cert7_3p8.boundary,Cert7_3p8.negative_mean,?_⟩
  intro x hx hu
  have ht : x^3 ≤ x^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hu])
  simp only [Quart.atSite,Quart.value,star,Cert7_3p8.form,Cert7_3p8.boundary]
  push_cast
  linarith only [hx,sq_nonneg x,ht,sq_nonneg (x^2)]

theorem Cert7_4p9.slack : Slack 7 Cert7_4p9.form 10 := by
  refine ⟨by norm_num,Cert7_4p9.boundary,Cert7_4p9.negative_mean,?_⟩
  intro x hx hu
  have ht : x^3 ≤ x^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hu])
  simp only [Quart.atSite,Quart.value,star,Cert7_4p9.form,Cert7_4p9.boundary]
  push_cast
  linarith only [hx,sq_nonneg x,ht,sq_nonneg (x^2)]

theorem Cert7_6p1.slack : Slack 7 Cert7_6p1.form 10 := by
  refine ⟨by norm_num,Cert7_6p1.boundary,Cert7_6p1.negative_mean,?_⟩
  intro x hx hu
  have ht : x^3 ≤ x^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hu])
  simp only [Quart.atSite,Quart.value,star,Cert7_6p1.form,Cert7_6p1.boundary]
  push_cast
  linarith only [hx,sq_nonneg x,ht,sq_nonneg (x^2)]

theorem Cert9_10.slack : Slack 9 Cert9_10.form 15 := by
  refine ⟨by norm_num,Cert9_10.boundary,Cert9_10.negative_mean,?_⟩
  intro x hx hu
  have ht : x^3 ≤ x^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hu])
  simp only [Quart.atSite,Quart.value,star,Cert9_10.form,Cert9_10.boundary]
  push_cast
  linarith only [hx,sq_nonneg x,ht,sq_nonneg (x^2)]

theorem Cert9_18.slack : Slack 9 Cert9_18.form 24 := by
  refine ⟨by norm_num,Cert9_18.boundary,Cert9_18.negative_mean,?_⟩
  intro x hx hu
  have ht : x^3 ≤ x^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hu])
  simp only [Quart.atSite,Quart.value,star,Cert9_18.form,Cert9_18.boundary]
  push_cast
  linarith only [hx,sq_nonneg x,ht,sq_nonneg (x^2)]

theorem Cert9_5.slack : Slack 9 Cert9_5.form 24 := by
  refine ⟨by norm_num,Cert9_5.boundary,Cert9_5.negative_mean,?_⟩
  intro x hx hu
  have ht : x^3 ≤ x^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hu])
  simp only [Quart.atSite,Quart.value,star,Cert9_5.form,Cert9_5.boundary]
  push_cast
  linarith only [hx,sq_nonneg x,ht,sq_nonneg (x^2)]

theorem Cert9_6p75.slack : Slack 9 Cert9_6p75.form 24 := by
  refine ⟨by norm_num,Cert9_6p75.boundary,Cert9_6p75.negative_mean,?_⟩
  intro x hx hu
  have ht : x^3 ≤ x^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hu])
  simp only [Quart.atSite,Quart.value,star,Cert9_6p75.form,Cert9_6p75.boundary]
  push_cast
  linarith only [hx,sq_nonneg x,ht,sq_nonneg (x^2)]

def slack9 : Row9 → ℝ
  | .low => 15
  | .high => 24

theorem slack_selected (r : Row9) : Slack 9 (selected r) (slack9 r) := by
  cases r
  · exact Cert9_10.slack
  exact Cert9_18.slack

end
end Leech24.Cycles
