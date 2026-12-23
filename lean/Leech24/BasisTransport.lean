import Leech24.Optimality

/-!
# The existence of an invertible map taking the fixed lattice to any full lattice
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

theorem carries_exists (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ P, Carries P L := by
  let b := Free.chooseBasis ℤ Standard.Λ
  let c := Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ
  let C := c.ofZLatticeBasis ℝ
  let e := Fintype.equivOfCardEq ((finrank_eq_card_basis B).symm.trans
    (finrank_eq_card_basis C))
  let P := (B.equiv C e).toContinuousLinearEquiv
  let M := P.toLinearMap.restrictScalars ℤ
  have hs : M '' Set.range B = Set.range C := by
    ext y
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨e i,(B.equiv_apply i C e).symm⟩
    rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨B i,⟨i,rfl⟩,B.equiv_apply i C e⟩
  have hm := Submodule.map_span M (Set.range B)
  rw [hs,show Submodule.span ℤ (Set.range B) = Standard.Λ from b.ofZLatticeBasis_span ℝ,
    show Submodule.span ℤ (Set.range C) = L from c.ofZLatticeBasis_span ℝ] at hm
  refine ⟨P,fun x => ?_⟩
  have he : P x ∈ L ↔ ∃ y ∈ Standard.Λ, P y = P x :=
    (show P x ∈ L ↔ P x ∈ Submodule.map M Standard.Λ from
      (congrArg (fun K : Submodule ℤ Space => P x ∈ K) hm.symm).to_iff).trans Submodule.mem_map
  rw [he]
  exact ⟨fun h => ⟨x,h,rfl⟩,by
    rintro ⟨y,hy,h⟩
    rwa [← P.injective h]⟩

end
end Leech24.Stability
