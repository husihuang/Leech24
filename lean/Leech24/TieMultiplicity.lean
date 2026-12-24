import Leech24.TieZero
import Leech24.SharedWeight
import Mathlib.Order.Interval.Finset.Fin

/-!
# A continuum of deformations realizing the weights in Appendix H.3
-/
namespace Leech24.Ties
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Packing Real
open scoped InnerProductSpace
variable {x y : Space} {i j : Ax} {r : ℕ} {η : ℝ} {K : Submodule ℝ Space}
  {P : Space ≃L[ℝ] Space}

open Stability

theorem v_injective (P : Space ≃L[ℝ] Space) : Function.Injective (fun i => pair (P (v i))) := by
  intro i j he
  apply v_lines
  rcases pair_eq.mp he with h | h
  · exact Or.inl (P.injective h)
  exact Or.inr (P.injective (by rw [map_neg,h]))

theorem Stretch.at_eight (hp : Stretch (U r) η P) (hη : 0 < η)
    (hx : x ∈ shell8 (deform P) (P (v 0))) : q x = 8 := by
  refine hx.2.antisymm ?_
  obtain ⟨y,rfl⟩ := P.surjective x
  exact (Ties.lower ((parity_iff P).mp hx.1).2).trans (hp.lower hη.le y)

theorem Stretch.line_set (hp : Stretch (U r) η P) (hr : r < 24) (hη : 0 < η) :
    lines (shell8 (deform P) (P (v 0))) =
    (fun i => pair (P (v i))) '' (↑(Finset.Iio (⟨r,hr⟩:Ax)) : Set Ax) := by
  ext s
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := P.surjective x
    have hy := (parity_iff P).mp hx.1
    have he := (Ties.lower hy.2).antisymm ((hp.lower hη.le y).trans hx.2)
    have hm := (hp.unchanged hη y).mp ((hp.at_eight hη hx).trans he)
    obtain ⟨i,hi⟩ := coordinates hy he.symm
    refine ⟨i,Finset.mem_Iio.mpr (show i.val < r from preserved.mp ?_),?_⟩
    · rcases hi with h|h
      · rwa [← h]
      rw [h] at hm
      exact (U r).neg_mem_iff.mp hm
    rcases hi with h|h
    · rw [h]
    simp only [h,map_neg,pair_neg]
  rintro ⟨i,hi,rfl⟩
  have hm : v i ∈ U r := preserved.mpr (show i < (⟨r,hr⟩ : Ax) from Finset.mem_Iio.mp hi)
  exact ⟨_,⟨(parity_iff P).mpr ⟨v_mem i,v_class 0 i⟩,
    (((hp.unchanged hη _).mpr hm).trans (v_q i)).le⟩,rfl⟩

theorem Stretch.line_count (hp : Stretch (U r) η P) (hr : r < 24) (hη : 0 < η) :
    Nat.card (↥(lines (shell8 (deform P) (P (v 0))))) = r := by
  rw [hp.line_set hr hη,Nat.card_coe_set_eq,Set.ncard_image_of_injOn (v_injective P).injOn,
    Set.ncard_coe_finset,Fin.card_Iio]

theorem Stretch.original (hp : Stretch (U r) η P) (hr : r < 24) (hη : 0 < η) :
    HasSum (fun x : paritySet (deform P) (P (v 0)) => weight (q x.val)) (2*(r:ℝ)/24) := by
  have hf : (shell8 (deform P) (P (v 0))).Finite := class_finite _ 8
  have hs : Nat.card (↥(shell8 (deform P) (P (v 0)))) = r*2 := by
    rw [signed_card (fun _ h => shell8_neg h) (by
      intro x hx
      apply ne_neg
      intro he
      have hh := hp.at_eight hη hx
      rw [he,q_zero] at hh
      norm_num at hh),hp.line_count hr hη]
  have hh := shell_sum hf (b := 1/24) (by
    intro x hx
    rw [hp.at_eight hη hx]
    norm_num [weight])
  rw [hs,show ((r*2:ℕ):ℝ)*(1/24) = 2*r/24 by push_cast;ring] at hh
  exact hh

theorem nonzero_class (P : Space ≃L[ℝ] Space) : ¬SameClass (deform P) (P (v 0)) 0 := by
  intro h
  rw [← map_zero P,class_iff P] at h
  have hh := lower h
  rw [q_zero] at hh
  norm_num at hh

/-- This includes r = 0. Its least squared norm is 8 + 2η even for η ≥ 1. -/
theorem examples (hr : r < 24) (hη : 0 < η) :
    ∃ P : Space ≃L[ℝ] Space, Stretch (U r) η P ∧ packingRadius (deform P) = 1 ∧
    coveringRadius (deform P)^2 ≤ 2+η ∧
    IsLeast (q '' paritySet (deform P) (P (v 0))) (if r = 0 then 8+2*η else 8) ∧
    Nat.card (↥(lines (shell8 (deform P) (P (v 0))))) = r ∧
    HasSum (fun x : paritySet (deform P) (P (v 0)) => weight (q x.val)) (2*(r:ℝ)/24) ∧
    HasSum (fun x : paritySet (deform P) (P (v 0)) => Selection.shared (deform P) x.val) 2 := by
  obtain ⟨P,hp⟩ := exists_stretch (U r) hη.le
  exact ⟨P,hp,hp.packing hη,hp.covering hη.le,hp.class_minimum hη,hp.line_count hr hη,
    hp.original hr hη,Selection.shared_class ((deform_carries P _).mp (v_mem 0))
      (nonzero_class P)⟩

end
end Leech24.Ties
