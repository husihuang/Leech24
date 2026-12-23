import Leech24.GolaySigns
import Leech24.CodeTransitive
import Leech24.FrobeniusBounds
import Leech24.HoleData25

/-!
# The coordinate stabilizer and its action on second moments
-/
namespace Leech24.Simplex
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Symmetry Finset
open Real (sqrt)
variable {x v e w : Space} {i j : Ax} {g : Aut}
  {b : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}
  {P : Space ≃L[ℝ] Space} {t B : ℝ}

open Matrix
open scoped Matrix
def FixFirst (g : Aut) := g.val (basisVec 0) = basisVec 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem separate_pair : ∀ i j : Ax, i ≠ j →
    ∃ k : Idx, poly k 0 = 0 ∧
    ((poly k i = 0 ∧ poly k j = 1) ∨ (poly k i = 1 ∧ poly k j = 0)) := by
  decide +kernel

theorem negate_pair (h : i ≠ j) :
    ∃ g : Aut, FixFirst g ∧ ∀ x, g.val x i*g.val x j = -(x i*x j) := by
  obtain ⟨k,hk,he⟩ := separate_pair i j h
  have hp : poly k ∈ polynomialCode := Submodule.subset_span (Set.mem_range_self k)
  refine ⟨⟨signIso _,aut_of_sign hp⟩,?_,fun x => ?_⟩
  · change signIso _ (basisVec 0) = _
    rw [sign_basis,if_pos hk]
  change flip (poly k) x i * flip (poly k) x j = _
  rcases he with h|h <;> simp [flip_at,h.1,h.2]

theorem fix_move (hi : i ≠ 0) (hj : j ≠ 0) :
    ∃ g : Aut, FixFirst g ∧ ∀ x, g.val x j = x i := by
  have hinj (k : Ax) (hk : k ≠ 0) : Function.Injective (![0,k] : Fin 2 → Ax) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hk,hk.symm]
  obtain ⟨e,he,ht⟩ := transitive polynomial_golay polynomial_golay (by decide)
    _ _ (hinj i hi) (hinj j hj)
  have h0 : e 0 = 0 := ht 0
  have h1 : e i = j := ht 1
  refine ⟨⟨axesIso e,aut_of_code he⟩,?_,fun x => ?_⟩
  · change axesIso e (basisVec 0) = _
    ext k
    simp only [axes_at,basis_at,Equiv.symm_apply_eq,h0]
  change axesIso e x j = _
  rw [axes_at,← h1,Equiv.symm_apply_apply]

end
end Leech24.Simplex
