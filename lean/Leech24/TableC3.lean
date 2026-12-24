import Leech24.ProjectMoments
import Leech24.PositiveSections
import Leech24.SectionPolynomial

/-!
# Table C3 with signed inner products and normalized surface measure
-/
namespace Leech24.Sections
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Rigidity Finset
open scoped InnerProductSpace
variable {w u v z : Space} {j : ℝ} {k n t : ℕ}

/-- The count is a count of vectors in a signed section. The projected
set has the same cardinality. The choice of orthonormal coordinates on
the orthogonal complement is immaterial. -/
def Row (w : Space) (j : ℝ) (n t : ℕ) : Prop :=
  (cut w j).card = n ∧ Nonempty (Chart w) ∧
    ∀ U : Chart w, (points U j).card = n ∧ IsDesign (points U j) t

theorem row_of_moments (hw : 0 < q w) (hp : 0 < 4 - j^2 / q w)
    (hc : (cut w j).card = n) (hn : 0 < n) (he : EqualPowers w j t) :
    Row w j n t := by
  have hr : 0 < radius w j := Real.sqrt_pos.mpr hp
  refine ⟨hc,chart_exists hw,fun U => ?_⟩
  have hi : (points U j).card = n := (card_image_of_injOn (project_inj U hr)).trans hc
  exact ⟨hi,design (card_pos.mp (hi.symm ▸ hn)) (point_unit U hw hr) (point_uniform U hr he)⟩

theorem table_C3 (hw : w ∈ Standard.Λ) :
    (q w = 4 → Row w 0 93150 7) ∧
    (q w = 6 → Row w 1 48600 5) ∧
    (q w = 10 → Row w 3 4050 1) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have hc : (cut w 0).card = 93150 :=
      card_zero (h := star_golay) (mem_sphere.mpr ⟨hw,h⟩)
    exact row_of_moments (by norm_num [h]) (by norm_num [h]) hc (by decide) (equal_four hw h)
  · exact row_of_moments (by norm_num [h]) (by norm_num [h])
      (count_six hw h) (by decide) (equal_six hw h)
  · exact row_of_moments (by norm_num [h]) (by norm_num [h])
      (count_ten hw h) (by decide) (equal_ten hw h)

end
end Leech24.Sections
