import Leech24.BasisTransport
import Leech24.Distortion

/-!
# The least distortion is attained
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

open Symmetry
omit [IsZLattice ℝ L] in
theorem finite_level (L : Submodule ℤ Space) [DiscreteTopology L] (b : ℝ) :
    {P | Carries P L ∧ distortion P ≤ b}.Finite := by
  let s := {P | Carries P L ∧ distortion P ≤ b}
  let D := {v ∈ (L : Set Space) | q v ≤ (1+b)*8}
  haveI : Finite ↥D := finite_balls L ((1+b)*8)
  let F (P : ↥s) (i : Ax) : ↥D :=
    ⟨P.val ((sqrt 2 * 2) • basisVec i),by
      obtain ⟨hm,hq⟩ := Frame.Shell.mem_sphere.mp (double_axis i)
      exact ⟨(P.property.1 _).mp hm,(distortion_bounds P.property.2 _).2.trans
        (le_of_eq (congrArg ((1+b)*·) hq))⟩⟩
  have hi : Function.Injective F := by
    intro P Q he
    have eq (i : Ax) : P.val (basisVec i) = Q.val (basisVec i) := by
      have hx := congrArg Subtype.val (congrFun he i)
      change P.val ((sqrt 2 * 2) • basisVec i) = Q.val ((sqrt 2 * 2) • basisVec i) at hx
      rw [map_smul,map_smul] at hx
      exact smul_right_injective Space (by positivity : sqrt 2 * 2 ≠ 0) hx
    apply Subtype.ext
    apply ContinuousLinearEquiv.ext
    funext x
    rw [← basis_sum x,map_sum,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,map_smul,eq]
  exact Finite.of_injective F hi

theorem delta_spec (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsLeast {s : ℝ | ∃ P, Carries P L ∧ distortion P = s} (delta L) := by
  obtain ⟨P,hp⟩ := carries_exists L
  let t := (finite_level L (distortion P)).toFinset
  have ht (T) : T ∈ t ↔ Carries T L ∧ distortion T ≤ distortion P := Set.Finite.mem_toFinset _
  obtain ⟨Q,hq,hm⟩ := t.exists_min_image distortion ⟨P,(ht P).mpr ⟨hp,le_rfl⟩⟩
  have he : IsLeast {s : ℝ | ∃ T, Carries T L ∧ distortion T = s} (distortion Q) := by
    refine ⟨⟨Q,((ht Q).mp hq).1,rfl⟩,?_⟩
    rintro _ ⟨T,hh,rfl⟩
    rcases le_total (distortion T) (distortion P) with h|h
    · exact hm T ((ht T).mpr ⟨hh,h⟩)
    exact ((ht Q).mp hq).2.trans h
  rw [delta,he.csInf_eq]
  exact he

theorem delta_le (h : Carries P L) : delta L ≤ distortion P :=
  (delta_spec L).2 ⟨P,h,rfl⟩

theorem minimizer_exists (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ P, Minimizer P L := (delta_spec L).1

theorem delta_nonneg (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 ≤ delta L := by
  obtain ⟨P,_,hh⟩ := minimizer_exists L
  rw [← hh]
  exact distortion_nonneg P

end
end Leech24.Stability
