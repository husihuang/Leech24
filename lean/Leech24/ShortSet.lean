import Leech24.DeltaZero

/-!
# A length cutoff identifies the minimal shell under small deformations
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

def shortSet (L : Submodule ℤ Space) [DiscreteTopology L] : Finset Space :=
  (finite_balls L 5).toFinset.filter fun x => 0 < q x ∧ q x < 5

omit [IsZLattice ℝ L] in
theorem mem_shortSet : x ∈ shortSet L ↔ x ∈ L ∧ x ≠ 0 ∧ q x < 5 := by
  simp only [shortSet,mem_filter,Set.Finite.mem_toFinset,Set.mem_setOf_eq,SetLike.mem_coe]
  constructor
  · rintro ⟨⟨hx,_⟩,hp,ht⟩
    exact ⟨hx,fun e => by rw [e,q_zero] at hp; exact (lt_irrefl _ hp),ht⟩
  rintro ⟨hx,hn,hh⟩
  exact ⟨⟨hx,hh.le⟩,q_pos hn,hh⟩

theorem shell_gap (hv : v ∈ Standard.Λ) (hn : v ≠ 0) (h : v ∉ shell4) : 6 ≤ q v := by
  have hl := standard_min v hv hn
  have he : q v ≠ 4 := fun he => h (mem_sphere.mpr ⟨hv,he⟩)
  obtain ⟨k,hk⟩ := standard_even v hv
  have hs : (2:ℝ) < k := by linarith only [hk,hl.lt_of_ne (Ne.symm he)]
  have ht : (3:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt (show 2 < k by exact_mod_cast hs)
  linarith only [ht,hk]

omit [IsZLattice ℝ L] in
theorem short_iff (h : Carries P L) (he : distortion P ≤ 1/10) :
    P v ∈ shortSet L ↔ v ∈ shell4 := by
  rw [mem_shortSet,← h]
  have hh := distortion_bounds he v
  constructor
  · rintro ⟨hv,hn,hq⟩
    by_contra hh'
    have hl := shell_gap hv (fun e => hn (by rw [e,map_zero])) hh'
    linarith only [hl,hh.1,hq]
  intro hv
  obtain ⟨hx,hq⟩ := mem_sphere.mp hv
  refine ⟨hx,?_,by linarith only [hh.2,hq]⟩
  intro hn
  rw [hn,q_zero] at hh
  linarith only [hh.1,hq]

omit [IsZLattice ℝ L] in
theorem short_image (h : Carries P L) (he : distortion P ≤ 1/10) :
    shortSet L = shell4.image P := by
  ext x
  obtain ⟨v,rfl⟩ := P.surjective x
  simp only [short_iff h he,Finset.mem_image,P.injective.eq_iff,exists_eq_right]

end
end Leech24.Stability
