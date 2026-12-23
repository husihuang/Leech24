import Leech24.GramWalks
import Leech24.SiteVariable

/-!
# Centering the three Gram traces and substituting them into the finite average
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {y₀ : I → Space} {a : I → ℝ} {E : I → I → ℝ} {p h : I}

structure Data where
  two : ℝ
  three : ℝ
  four : ℝ

def Data.p2 (D : Data) := D.two - 1/6
def Data.p3 (D : Data) := D.three - D.two/4 + 1/36
def Data.p4 (D : Data) := D.four - D.three/3 + D.two/24 - 1/288

def raw (a : I → ℝ) (E : I → I → ℝ) : Data :=
  ⟨closed a E 1,closed a E 2,closed a E 3⟩

def powerData (r : Ax → ℝ) : Data := ⟨specPow r 2,specPow r 3,specPow r 4⟩

theorem Resolves.data (hr : Resolves y₀ a u r) (he : GramOf y₀ E) :
    raw a E = powerData r := by
  unfold raw powerData
  rw [hr.trace he,hr.trace he,hr.trace he]

theorem shift_two (hs : ∑ i, r i = 2) : specPow (centered r) 2 = (powerData r).p2 := by
  simp only [specPow,centered,show ∀ x : ℝ, (x-1/12)^2 = x^2 - x/6 + 1/144 by intro x; ring,
    sum_add_distrib,sum_sub_distrib,← sum_div,hs,sum_const,card_univ,nsmul_eq_mul,Ax,Fintype.card_fin]
  simp only [Data.p2,powerData,specPow]
  push_cast; ring

theorem shift_three (hs : ∑ i, r i = 2) : specPow (centered r) 3 = (powerData r).p3 := by
  simp only [specPow,centered,show ∀ x : ℝ, (x-1/12)^3 = x^3 - x^2/4 + x/48 - 1/1728 by
      intro x; ring,sum_add_distrib,sum_sub_distrib,← sum_div,hs,sum_const,card_univ,
    nsmul_eq_mul,Ax,Fintype.card_fin]
  simp only [Data.p3,powerData,specPow]
  push_cast; ring

theorem shift_four (hs : ∑ i, r i = 2) : specPow (centered r) 4 = (powerData r).p4 := by
  simp only [specPow,centered,show ∀ x : ℝ,
      (x-1/12)^4 = x^4 - x^3/3 + x^2/24 - x/432 + 1/20736 by intro x; ring,
    sum_add_distrib,sum_sub_distrib,← sum_div,hs,sum_const,card_univ,nsmul_eq_mul,Ax,Fintype.card_fin]
  simp only [Data.p4,powerData,specPow]
  push_cast; ring

theorem site_moments (b : OB) (hd : ∑ i, d i = 0) (ha : ∑ i, a i = 1)
    (he : GramOf y₀ E) (hq : ∀ i, q (y₀ i) = 2) :
    Moments d (raw a E).p2 (raw a E).p3 (raw a E).p4 (siteValue b d a y₀) := by
  obtain ⟨u,r,hr⟩ := resolution y₀ a
  have hs := hr.trace_two ha hq
  rw [hr.identity b hd,hr.data he,← shift_two hs,← shift_three hs,← shift_four hs]
  exact moments b u hd (centered_sum hs)

end
end Leech24.Symmetry
