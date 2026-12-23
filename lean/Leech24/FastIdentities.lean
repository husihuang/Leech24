import Leech24.LiteralWords

/-!
# Equality of the small-check arithmetic and the full lattice series
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

variable {D w t a len z : ℕ}

theorem unsignedB_eq (hc : CenterTest n C) (D : ℕ) (b : ℤ) (w : ℕ) :
    Fast.unsignedB n D b w = ∏ i, unsigned n D (raw n C b (decoded w) i) := by
  rw [Fast.unsignedB,prodZ_eq,← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  rw [Fast.selectInt,← raw_eq hc b w i]
  cases w.testBit i.val <;> rfl

theorem signedB_eq (hc : CenterTest n C) (D : ℕ) (b : ℤ) (w : ℕ) :
    Fast.signedB n D b w = ∏ i, signed n D (raw n C b (decoded w) i) := by
  rw [Fast.signedB,prodZ_eq,← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  rw [Fast.selectInt,← raw_eq hc b w i]
  cases w.testBit i.val <;> rfl

theorem entry_eq (hc : CenterTest n C) (b : ℤ) (w : ℕ) :
    Fast.entry n b w = bucket n 7 b (raw n C b (decoded w)) := by
  simp only [Fast.entry,floorB_eq hc,unsignedB_eq hc,signedB_eq hc,
    bucket,parityCount,retain,start,index,Fast.sign,character,Fast.power,exponent]

theorem word_term (hc : CenterTest n C) (t : ℕ) :
    Fast.atWord n t = atWord n 7 C t := by
  rw [Fast.atWord,word_ok t (le_refl 12),entry_eq hc,entry_eq hc]
  rfl

theorem block_eq (hc : CenterTest n C) (a len : ℕ) :
    Fast.block n a len = batch n 7 C a len := by
  simp only [Fast.block,sumN_eq,word_term hc,batch]

theorem from_fast (hc : CenterTest n C) (h : Fast.Valid n a len z) : Valid n C a len z := by
  unfold Fast.Valid at h
  rw [block_eq hc] at h
  exact h

variable {a' len' u v : ℕ}

theorem copied (hc : CenterTest n C) (h : Fast.Valid n a len u) (he : u = z) :
    Valid n C a len z := by
  subst z
  exact from_fast hc h

theorem joined (hp : Valid n C a len u) (hq : Valid n C a' len v)
    (ha : a+len = a') (hl : len+len = len')
    (he : (u+v) % modulus n 7 = z) : Valid n C a len' z := by
  subst a' len'
  exact merge hp hq he

end
end Leech24.Counting
