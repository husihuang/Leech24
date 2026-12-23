import Leech24.RankOneFamily

/-!
# Both sides of the linear estimate on an explicit one-parameter deformation
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}


open Frame.Shell Extraction Rigidity

open ExteriorBounds
variable {t : ℝ}

theorem stretch_distance (ht : 0 ≤ t) (hu : t ≤ 1/10)
    (he : err P.toLinearMap = stretch t) :
    delta (deform P) = t := by
  have hh : distortion P = t := by
    rw [distortion,he,stretch_norm ht]
  exact (short_minimizes (deform_carries P) (hh.trans_le hu)).2.symm.trans hh

theorem stretch_bounds (ht : 0 < t) (hu : t ≤ 5/10000000)
    (he : err P.toLinearMap = stretch t) :
    packingRadius (deform P) = 1 ∧ delta (deform P) = t ∧
    t/12 < coveringRadius (deform P)^2 - 2 ∧ coveringRadius (deform P)^2 - 2 ≤ 2*t := by
  have hr := stretch_packing ht.le he
  have hd := stretch_distance ht.le (by linarith only [hu]) he
  have hn : ¬ Isometric (deform P) := fun hi => ht.ne' (hd.symm.trans (delta_zero.mpr hi))
  have hh := strict_G1 (unit_min hr) hn
  rw [hd,min_eq_right (by linarith only [hu])] at hh
  exact ⟨hr,hd,by linarith only [hh],by rw [← hd]; exact delta_upper _⟩

theorem sharp_family (ht : 0 < t) (hu : t ≤ 5/10000000) :
    ∃ P : Space ≃L[ℝ] Space, err P.toLinearMap = stretch t ∧
      packingRadius (deform P) = 1 ∧ delta (deform P) = t ∧
      t/12 < coveringRadius (deform P)^2 - 2 ∧ coveringRadius (deform P)^2 - 2 ≤ 2*t := by
  obtain ⟨P,hP⟩ := stretch_map ht.le (by linarith only [hu])
  exact ⟨P,hP,stretch_bounds ht hu hP⟩

end
end Leech24.Stability
