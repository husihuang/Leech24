import Leech24.LiftedWeight

/-!
# Charging each marked arc to its own selected vector
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Angle Real
variable {w : Node → Space} {i j : Node} {P : Diagram}

open MeasureTheory
variable {L : Submodule ℤ Space} {x : Space} {s : ℝ}

variable {I : Type*}

structure Arrows (L : Submodule ℤ Space) (s : Finset I) where
  vector : I → Space
  mass : I → ℝ
  mem : ∀ i ∈ s, vector i ∈ L
  chosen : ∀ i ∈ s, Selection.mark L (vector i) = 1
  upper : ∀ i ∈ s, q (vector i) ≤ 8.000004
  nonneg : ∀ i ∈ s, 0 ≤ mass i
  around : ∀ u, (∑ i ∈ s, if vector i = u then mass i else 0) ≤ 1

namespace Arrows
variable {t : Finset I} (M : Arrows L t)

def charge (i : I) (x : L) :=
  (if M.vector i = x.val then M.mass i else 0) * core L x.val

theorem at_vector (x : L) : (∑ i ∈ t, M.charge i x) ≤ core L x.val := by
  rw [show (∑ i ∈ t, M.charge i x) =
      (∑ i ∈ t, if M.vector i = x.val then M.mass i else 0) * core L x.val from
    (Finset.sum_mul _ _ _).symm]
  exact mul_le_of_le_one_left (core_nonneg _ _) (M.around _)

theorem total [DiscreteTopology L] :
    (∑ i ∈ t, M.mass i * edgeFactor (q (M.vector i))) ≤ ∑' x : L, core L x.val := by
  have he i (hi : i ∈ t) : HasSum (M.charge i) (M.mass i * edgeFactor (q (M.vector i))) := by
    let y : L := ⟨M.vector i,M.mem i hi⟩
    refine (hasSum_ite_eq y _).congr_fun fun x => ?_
    by_cases h : y = x
    · subst x; simp [charge,y,core,M.chosen _ hi]
    · have hn : M.vector i ≠ x.val := fun he => h (Subtype.ext he)
      simp [charge,hn,Ne.symm h]
  exact hasSum_le M.at_vector (hasSum_sum he) (core_sum L).hasSum

end Arrows

end
end Leech24.Lifted
