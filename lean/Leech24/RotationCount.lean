import Leech24.RotationCriterion
import Leech24.RotationTotal
import Leech24.ProfileSweep

/-!
# The number of affected inputs in Appendix B.9.3
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

def energyOf (x : Six) := x.a+4*x.b+9*x.c+16*x.d+25*x.e+36*x.f

def marker (j : Fin 3) (x : Six) :=
  if energyOf x ≤ 352 then ((input7 j x).b + (input7 j x).f)%2 else 0

theorem indicator (D : Parts) (w : Word) (hw : 2 ∣ (supp w).card) (j : Fin 3) (h : ℤ) :
    marker j (sort7 j (raw (rotate D).sizes ((rotate D).weights w))) =
      if incorrect D w (multiplier j) h then 1 else 0 := by
  let R := rotate D
  let r := raw R.sizes (R.weights w)
  let B := baseVec 7 (multiplier j) (R.labels 7) w
  let x := sort7 j r
  have hk : input7 j x = r := (reorder j).apply_symm_apply r
  have hx : Realized 7 (multiplier j) (input7 j x) B := by rw [hk];exact realize _ _ _ _
  have he : 2 ∣ tot B := by
    apply even7 hx
    rw [← (preserved7 j x).2,hk]
    change 2 ∣ size3 (R.weights w)
    rwa [R.weights_sum]
  have hb := bounded7 hx
  have hq : Frame.energy B = energyOf x := by
    rw [energy7 hb,← hist7_eq hx]
    rfl
  have hs : (input7 j x).b + (input7 j x).f = width w D.C + width w D.B := by
    rw [hk]
    rfl
  change marker j x = _
  rw [marker,hs,incorrect_diff,diff_iff hb he,hq]
  split_ifs <;> omega

theorem marker_total (x : Six) :
    (∑ j : Fin 3, marker j x) = alteration x.a x.b x.c x.d x.e x.f := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change marker 0 x + (marker 1 x + marker 2 x) = _
  rw [← add_assoc]
  simp only [marker,energyOf,alteration]
  split
  · rfl
  rfl

def changes :=
  ∑ w ∈ wordWeights, ∑ a ∈ range (w+1), ∑ c ∈ range (w-a+1),
    ∑ b ∈ range (24-w+1), ∑ d ∈ range (24-w-b+1),
      ∑ j : Fin 3, marker j (six w a c b d)

/-- Each profile here is taken *after* rotation. Through the inverse
permutation it specifies a unique original triple of lengths and weights. -/
theorem changed_count : changes = 35368 := by
  rw [← rotation_total,weights_sum]
  simp only [changes,marker_total,byWeight,upto_sum,six]

end
end Leech24.Comparison
