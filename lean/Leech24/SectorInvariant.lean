import Leech24.SectorPerm

/-!
# Permutation invariance of the measure on positive directions
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι]

open scoped Pointwise

omit [Fintype ι] in
theorem permute_smul (e : Equiv.Perm ι) (x : ι → ℝ) (r : ℝ) :
    permute e (r • x) = r • permute e x := by
  ext i; simp [permute_apply]

theorem preimage_cone (e : Equiv.Perm ι) (s : Set (Surface ι)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (turn e ⁻¹' s)) =
      permute e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨r,hr,_,⟨turn e v,hv,rfl⟩,(permute_smul e v.val r).symm⟩
  · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,he⟩
    have ht : turn e (turn e.symm v) = v := (turns e).apply_symm_apply v
    refine ⟨r,hr,_,⟨turn e.symm v,by rw [mem_preimage,ht]; exact hv,rfl⟩,?_⟩
    apply (permute e).injective
    rw [permute_smul,← he]
    exact congrArg (fun z : Surface ι => r • z.val) ht

theorem permute_preserve (e : Equiv.Perm ι) : MeasurePreserving (permute e) :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) e.symm

theorem sphere_preserve (e : Equiv.Perm ι) :
    MeasurePreserving (turn e) (volume.toSphere) (volume.toSphere) := by
  refine ⟨turn_measurable e,?_⟩
  ext s hs
  rw [Measure.map_apply (turn_measurable e) hs,Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((turn_measurable e) hs),preimage_cone,
    (permute_preserve e).measure_preimage_equiv]

theorem sector_preserve (e : Equiv.Perm ι) :
    MeasurePreserving (turn e) (sphereMeasure ι) (sphereMeasure ι) := by
  have hh : turn e ⁻¹' sector ι = sector ι := by
    ext v
    simp only [mem_preimage,sector,mem_setOf_eq,turn_apply]
    exact ⟨fun h i => by simpa using h (e.symm i),fun h i => h (e i)⟩
  have h := (sphere_preserve e).restrict_preimage (sector_open ι).measurableSet
  rwa [hh] at h

end
end Leech24.Dirichlet
