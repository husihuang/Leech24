import Leech24.GridChain
import Leech24.DirectionBands

/-!
# Verifying adjacent horizontal strips without any sampling of the eigenvalues
-/
namespace Leech24.SpectrumGrid
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Rigidity Cycles Symmetry Finset
variable {T : Space ≃L[ℝ] Space} {S : Strain T}
variable {d : Ax → ℝ} {h ε A K V U B C J : ℝ}

variable {P : Row} {Y : Band} {a k x y z i j ε₀ ρ : ℚ}
variable {M : Mode}

structure Strip where
  band : Band
  first : List Piece
  second : List Piece
  line : band.valid = true
  intercept : band.w ≤ 0
  exact_check : chain .base band Mode.base.start first = true
  relaxed_check : chain .relaxed band Mode.relaxed.start second = true

theorem Strip.sound (s : Strip) (hr : Region S h M) (hh : s.band.holds h) : wins S h M := by
  cases M
  · exact chain.sound hr s.line s.intercept hh hr.start s.exact_check
  exact chain.sound hr s.line s.intercept hh hr.start s.relaxed_check

def sweep (i : ℚ) : List Strip → Bool
  | [] => decide (23/10 ≤ i)
  | s :: rest => decide (s.band.l ≤ i) && sweep s.band.r rest

theorem sweep.sound (hr : Region S h M) (hi : (i:ℝ) ≤ h)
    {ss : List Strip} (ht : sweep i ss = true) : wins S h M := by
  induction ss generalizing i with
  | nil =>
    rw [sweep,decide_eq_true_eq] at ht
    have he := Rat.cast_le (K := ℝ) |>.mpr ht
    push_cast at he
    have hh : h < 2.3 := by
      by_contra! hl
      obtain ⟨t,ht⟩ := hr.bottom.attained (by linarith only [hl])
      linarith only [hl,ht,S.above t]
    linarith only [hi,he,hh]
  | cons s rest ih =>
    rw [sweep,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases le_total h (s.band.r:ℝ) with hh|hh
    · exact s.sound hr ⟨(Rat.cast_le.mpr ht.1).trans hi,hh⟩
    exact ih hh ht.2

end
end Leech24.SpectrumGrid
