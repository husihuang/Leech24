import Leech24.RotationPair0
import Leech24.RotationPair1
import Leech24.RotationPair2
import Leech24.RotationPair3
import Leech24.RotationPair4

/-!
# The total over the admissible weights in B.9.3
-/
namespace Leech24.Comparison

theorem rotation_total : weights byWeight = 35368 := by
  have h : weights byWeight = byWeight 0 + byWeight 8 + byWeight 10 + byWeight 12 + byWeight 14 + byWeight 16 + byWeight 18 + byWeight 20 + byWeight 22 + byWeight 24 := by
    simp [weights,upto,accumulate,Nat.add_assoc]
  rw [h,changed0,changed8,changed10,changed12,changed14,changed16,changed18,changed20,changed22,changed24]

end Leech24.Comparison
