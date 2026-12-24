import Leech24.FractionOptimum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The conditional row for arbitrary signed mixtures
-/
namespace Leech24.Shortened
noncomputable section


open Finset

/-- T contains the nonzero types. The zero type has mass one. A proof
of this identity needs only the linear balance condition. -/
theorem equation_B9 {ι : Type*} (T : Finset ι) (mass weight : ι → ℝ)
    (s B : ℝ) (he : (∑ i ∈ T, mass i*(2*weight i-s)) = s) :
    (∑ i ∈ T, mass i*(2*(B-1)*weight i-B*s)) = s*(B-(1+∑ i ∈ T, mass i)) := by
  have hi (i : ι) : mass i*(2*(B-1)*weight i-B*s) =
      (B-1)*(mass i*(2*weight i-s)) - s*mass i := by ring
  simp only [hi,sum_sub_distrib,← mul_sum,he]
  ring

end
end Leech24.Shortened
