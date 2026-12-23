import Leech24.SextetOctads

/-!
# Excluding octads in a refinement of the mixed multiplicity patterns
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

variable {R S : Mult I} {g : Rot}

variable {p : Choice I}

theorem Separated.tile_count (hs : Separated c) (hd : Function.Injective (refineBy c p))
    (i : Ax) (hi : i ∈ labels c) :
    freq c i = (labels (refineBy c p) ∩ tile (tetrad i)).card := by
  obtain ⟨a,rfl⟩ := mem_labels.mp hi
  have he : (positions c (c a)).image (refineBy c p) =
      labels (refineBy c p) ∩ tile (tetrad (c a)) := by
    ext j
    constructor
    · rintro hj
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
      exact mem_inter.mpr ⟨in_labels _ _,mem_tile.mpr (by rw [refine_tet,mem_positions.mp hb])⟩
    intro hj
    obtain ⟨hx,hy⟩ := mem_inter.mp hj
    obtain ⟨b,rfl⟩ := mem_labels.mp hx
    rw [mem_tile,refine_tet] at hy
    exact mem_image.mpr ⟨b,mem_positions.mpr (hs _ _ hy),rfl⟩
  rw [← he,card_image_of_injective _ hd]; rfl

theorem Doubled.heavy (h : Doubled c) (hz : ¬Paired c) :
    ∃ i ∈ labels c, 4 ≤ freq c i := by
  by_contra! hh
  apply hz
  intro i hi
  obtain ⟨n,hn⟩ := h i hi
  have hp := freq_pos.mpr hi
  have := hh i hi
  omega

theorem no_mixed_octad (hs : Separated c) (hd : Doubled c) (hn : ¬Paired c)
    (hi : i ∈ labels c) (he : freq c i = 2) : ¬Oct (refineBy c p) := by
  intro ho
  obtain ⟨j,hj,hf⟩ := hd.heavy hn
  have ne : tetrad i ≠ tetrad j := by
    obtain ⟨a,rfl⟩ := mem_labels.mp hi
    obtain ⟨b,rfl⟩ := mem_labels.mp hj
    intro eq
    rw [hs a b eq] at he
    omega
  rw [hs.tile_count ho.1 i hi] at he
  rw [hs.tile_count ho.1 j hj] at hf
  have ha := tile_pair ne
  have hb : labels (refineBy c p) = tile (tetrad i) ∪ tile (tetrad j) := by
    apply overlap ho.2 ha
    rw [inter_union_distrib_left,card_union_of_disjoint
      ((tile_disjoint ne).mono inter_subset_right inter_subset_right)]
    omega
  rw [hb,inter_eq_right.mpr subset_union_left,tile_size] at he
  contradiction

end
end Leech24.Symmetry
