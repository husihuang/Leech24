import Leech24.RadialSegment

/-!
# Agreement of the cleared numerator with the radial correction
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d t : ℝ} {s : Bool}

namespace Band
variable {B : Band} {p : Plan}

theorem guard_iff : B.guard p = true ↔ B.a < B.b ∧
    clean B.a B.b 2 = true ∧ checkRamps B.a B.b 1 p.weights = true ∧
    Transfer.check p.gap B.a B.b = true := by
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem inner_pos (hd : 0 ≤ d) (hu : d ≤ 2) (s : Bool) :
    0 < 1 + 2*Window.dev (axis s d) := by
  cases s <;> simp [axis,Window.dev] <;> linarith

theorem correction (hp : p.Valid) (hc : B.guard p = true)
    (hn : 0 ≤ B.dist t) (ht : InBand p.gap B.a B.b (B.dist t)) :
    0 < B.den t ∧ B.num p t = B.den t * p.side B.s (B.dist t) := by
  obtain ⟨_,hg,hw,htr⟩ := guard_iff.mp hc
  have he : (B.Z p).val (B.dist t) = weightSum (B.dist t) 1 p.weights :=
    ramps_ok ht hw
  have hh : (B.T p).val (B.dist t) = p.tr.eval p.gap B.s (B.dist t) :=
    Transfer.piece_ok _ hp.nonneg ht htr _
  rw [num,he,hh,Plan.side,Band.x]
  by_cases ha : 2 ≤ B.a
  · have hle : 2 ≤ B.dist t := le_trans (by exact_mod_cast ha : (2:ℝ) ≤ B.a) ht.lo
    have hz := zero_far (l := p.weights) (i := 1) (by have := hp.length; omega) hle
    simp [hz,den,ha]
  rw [clean,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hg
  have hu : B.dist t ≤ 2 := ht.hi.trans (by exact_mod_cast hg.resolve_right ha)
  have hv := inner_pos hn hu B.s
  simp only [den,if_neg ha,Band.x,Window.h]
  refine ⟨hv,?_⟩
  field_simp
  ring

end Band

end
end Leech24.Radial
