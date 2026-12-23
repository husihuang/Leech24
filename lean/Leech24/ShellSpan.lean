import Leech24.ShellGenerators

/-!
# The minimal shell generates the full lattice over the integers
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

open Frame.Shell Rigidity Extraction
variable {v w : Space}

def generated := Submodule.span ℤ (shell4 : Set Space)

def pulledSpan := generated.comap
  ((dilate Space (sqrt 2) (by positivity)).toLinearMap.restrictScalars ℤ)

theorem diff_mem (i : Ax) : basisVec i - basisVec 0 ∈ pulledSpan := by
  by_cases he : i = 0
  · rw [he,sub_self]; exact pulledSpan.zero_mem
  change sqrt 2 • (basisVec i - basisVec 0) ∈ generated
  apply Submodule.subset_span
  change _ ∈ shell4
  simpa [basisVec] using (difference_num i he).mem

theorem double_mem : basisVec 0 + basisVec 0 ∈ pulledSpan := by
  have he : basisVec 0 + basisVec 1 ∈ pulledSpan := by
    change sqrt 2 • (basisVec 0 + basisVec 1) ∈ generated
    apply Submodule.subset_span
    change _ ∈ shell4
    simpa [basisVec] using pair_num.mem
  convert pulledSpan.sub_mem he (diff_mem 1) using 1
  abel

theorem shift_mem : Frame.shift ∈ pulledSpan := by
  have he : quarter 0 - basisVec 0 ∈ pulledSpan := by
    change sqrt 2 • (quarter 0 - basisVec 0) ∈ generated
    apply Submodule.subset_span
    change _ ∈ shell4
    simpa [basisVec,sub_eq_add_neg] using extra_num.mem
  convert pulledSpan.add_mem he double_mem using 1
  change quarter 0 + basisVec 0 = _
  abel

theorem shell_span : Submodule.span ℤ (shell4 : Set Space) = Standard.Λ := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ hx => (mem_sphere.mp hx).1
  have hp (i) : half (poly i) ∈ pulledSpan := by
    change sqrt 2 • half (poly i) ∈ generated
    apply Submodule.subset_span
    change _ ∈ shell4
    simpa using (octad_num i).mem
  intro x hx
  obtain ⟨u,rfl⟩ := (dilate Space (sqrt 2) (by positivity)).surjective x
  change sqrt 2 • u ∈ (Standard.Λ : Set Space) at hx
  rw [standard_set,← model_iff] at hx
  exact Symmetry.model_generation diff_mem double_mem hp shift_mem u hx

omit [IsZLattice ℝ L] in
theorem short_generates (h : Carries P L) (he : distortion P ≤ 1/10) :
    Submodule.span ℤ (shortSet L : Set Space) = L := by
  let M := P.toLinearMap.restrictScalars ℤ
  rw [short_image h he,Finset.coe_image]
  change Submodule.span ℤ (M '' (shell4 : Set Space)) = _
  rw [← Submodule.map_span,shell_span]
  exact SetLike.coe_injective (Packing.carries_image h)

end
end Leech24.Stability
