import Leech24.RectangleOffsets

/-!
# Opposite labels in a coherently oriented square
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A] [Binary G]
variable {U V : AddSubgroup G}
variable {x y z t u v a b : G} {r s w h k : A}

namespace Model
variable (m : Model A G)

theorem balanced (h₁ : m.ok (r-w)) (h₂ : m.ok (s-w)) (h₃ : m.ok (r-k)) (h₄ : m.ok (s-k))
    (he : m.p r+m.p s = m.p w+m.p k) (hn : m.p r ≠ m.p s) : r+s = w+k := by
  have ea := pair_swap.mp he
  have eb := pair_swap.mp (he.trans (add_comm _ _))
  rcases m.uniq h₁ h₄ (by simpa only [map_sub,sub] using ea) with ha|ha
  · rcases m.uniq h₃ h₂ (by simpa only [map_sub,sub] using eb) with hb|hb
    · apply False.elim
      apply hn
      apply congrArg m.p
      apply m.halve
      calc
        r+r = r-w+(r-k)+(w+k) := by abel
        _ = s-k+(s-w)+(w+k) := by rw [ha,hb]
        _ = s+s := by abel
    · calc
        r+s = r-k+(s-w)+(w+k) := by abel
        _ = w+k := by rw [hb]; abel
  · calc
      r+s = r-w+(s-k)+(w+k) := by abel
      _ = w+k := by rw [ha]; abel

end Model

end
end Leech24.Short
