import Leech24.ComparisonSigns
import Leech24.ComparisonCorrect

/-!
# Every block profile gives the same decision as an integral lift test
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

def choiceBit (u h : ℤ) := (((u-2*h)/2)%2).toNat

def out3 (x : Four) (h : ℤ) := at3 x.a x.b x.c x.d (choiceBit (eval3 x id) h)

def out7 (k : Fin 3) (x : Six) (h : ℤ) :=
  at7 x.a x.b x.c x.d x.e x.f (choiceBit (eval7 k x id) h)

theorem block3 {x : Four} (hx : Realized 3 1 (input3 x) B) (hw : 2 ∣ x.odd) (h : ℤ) :
    Correct 3 B h (keep3 B) (out3 x h) := by
  have ht : phase B h = choiceBit (eval3 x id) h := by rw [phase,tag,tot3 hx,choiceBit]
  have hu := correct3 (bounded3 hx) (even3 hx hw) h
  rw [ht] at hu
  unfold out3
  rw [← hist3_eq hx] at hu ⊢
  exact hu

theorem block7 {k : Fin 3} {x : Six} (hx : Realized 7 (multiplier k) (input7 k x) B)
    (hw : 2 ∣ x.odd) (h : ℤ) : Correct 7 B h (keep7 B) (out7 k x h) := by
  have ht : phase B h = choiceBit (eval7 k x id) h := by rw [phase,tag,tot7 hx,choiceBit]
  have hu := correct7 (bounded7 hx) (even7 hx hw) h
  rw [ht] at hu
  unfold out7
  rw [← hist7_eq hx] at hu ⊢
  exact hu

theorem every7 (D : Parts) (w : Word) (hw : 2 ∣ (supp w).card) (k : Fin 3) (h : ℤ) :
    let B := baseVec 7 (multiplier k) (D.labels 7) w
    let x := sort7 k (raw D.sizes (D.weights w))
    Correct 7 B h (keep7 B) (out7 k x h) := by
  let r := raw D.sizes (D.weights w)
  have hk : input7 k (sort7 k r) = r := (reorder k).apply_symm_apply r
  apply block7
  · rw [hk]
    exact realize _ _ _ _
  rw [← (preserved7 k (sort7 k r)).2,hk]
  change 2 ∣ size3 (D.weights w)
  rwa [D.weights_sum]

theorem every3 (D : Parts) (hc : D.C = ∅) (w : Word)
    (hw : 2 ∣ (supp w).card) (h : ℤ) :
    let B := baseVec 3 1 (D.labels 3) w
    let x := sort3 (raw D.sizes (D.weights w))
    Correct 3 B h (keep3 B) (out3 x h) := by
  let r := raw D.sizes (D.weights w)
  have hk : input3 (sort3 r) = r := by
    apply inverse3 <;> simp [r,raw,Parts.sizes,Parts.weights,hc,width]
  apply block3
  · rw [hk]
    exact realize _ _ _ _
  rw [← (preserved3 (sort3 r)).2.2.1,hk]
  change 2 ∣ size3 (D.weights w)
  rwa [D.weights_sum]

end
end Leech24.Comparison
