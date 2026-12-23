import Leech24.ObjectivePath

/-!
# Symmetry and common active sets of a Voronoi face

Faces are defined as sections. The lemmas apply even to a redundant
bisector, and the symmetry is proved on the lattice points themselves.
-/
namespace Leech24.Voronoi
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {w p z x d : V}

def face (L : Submodule ℤ V) (w : V) := slice L w (q w / 2)
def corners (L : Submodule ℤ V) (w : V) := vertices L w (q w / 2)

theorem face_active (hw : w ∈ L) (hp : p ∈ face L w) : w ∈ active L p := by
  refine ⟨hw, ?_⟩
  rw [real_inner_comm w p]
  linarith [hp.2]

theorem face_midpoint (hm : MinSq (L : Set V) 4) (hw : w ∈ L) (hq : q w ≤ 8) :
    (1/2 : ℝ) • w ∈ face L w := by
  constructor
  · intro x hx
    rw [real_inner_smul_left]
    by_cases h₀ : x = 0
    · simp [h₀]
    by_cases he : w = x
    · subst x
      rw [real_inner_self_eq_norm_sq, q]
      linarith
    have ht := hm.pair hw hx he
    rw [q_sub] at ht
    linarith [hm _ hx h₀]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, q]
    ring

theorem reflected_length (hp : p ∈ face L w) : q (w-p) = q p := by
  rw [q_sub]
  linarith [hp.2]

theorem reflect_mem (hw : w ∈ L) (hp : p ∈ face L w) : w-p ∈ face L w := by
  constructor
  · apply near_iff.mpr
    intro x hx
    rw [reflected_length hp, show w-p-x = w-x-p by abel, q_sub_comm]
    exact near_iff.mp hp.1 _ (L.sub_mem hw hx)
  · rw [inner_sub_right, real_inner_self_eq_norm_sq, hp.2, q]
    ring

theorem reflect_active (hw : w ∈ L) (hp : p ∈ face L w) (hx : x ∈ active L p) :
    w-x ∈ active L (w-p) := by
  refine active_iff.mpr ⟨L.sub_mem hw hx.1, ?_⟩
  rw [reflected_length hp, show w-x-(w-p) = p-x by abel, q_sub_comm]
  exact (active_iff.mp hx).2

theorem reflect_corner (hw : w ∈ L) (hp : p ∈ corners L w) : w-p ∈ corners L w := by
  refine ⟨reflect_mem hw hp.1, top_unique ?_⟩
  rw [← hp.2]
  apply Submodule.span_le.mpr
  rintro x (rfl | hx)
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · have h₁ : w ∈ normals L w (w-p) := Submodule.subset_span (Set.mem_insert _ _)
    have h₂ : w-x ∈ normals L w (w-p) :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (reflect_active hw hp.1 hx))
    simpa using (normals L w (w-p)).sub_mem h₁ h₂

theorem reflect_max (hw : w ∈ L) (hm : maximizes (face L w) d p) :
    maximizes (face L w) (-d) (w-p) := by
  intro x hx
  have hh := hm _ (reflect_mem hw hx)
  rw [inner_sub_right] at hh
  rw [inner_neg_left, inner_neg_left, inner_sub_right]
  linarith

def mid (p z : V) := (1/2 : ℝ) • (p+z)

theorem mid_face (hp : p ∈ face L w) (hz : z ∈ face L w) : mid p z ∈ face L w := by
  constructor
  · intro x hx
    rw [mid, real_inner_smul_left, inner_add_left]
    linarith [hp.1 x hx, hz.1 x hx]
  · rw [mid, real_inner_smul_right, inner_add_right, hp.2, hz.2]
    ring

theorem mid_active (hp : p ∈ cell L) (hz : z ∈ cell L) :
    active L (mid p z) ⊆ active L p ∩ active L z := by
  intro x hx
  have he := hx.2
  rw [mid, real_inner_smul_left, inner_add_left] at he
  exact ⟨⟨hx.1, by linarith [hz x hx.1, hp x hx.1]⟩, ⟨hx.1, by linarith [hp x hx.1, hz x hx.1]⟩⟩

theorem mid_max {K : Set V} (hp : maximizes K d p) (hz : maximizes K d z) :
    maximizes K d (mid p z) := by
  intro x hx
  rw [mid, real_inner_smul_right, inner_add_right]
  linarith [hp x hx, hz x hx]

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

/-- A direction on the avoiding path has at least 24 common active
lattice points at any two of its maximizers. -/
theorem common_count (hc : CoversSq (L : Set V) 2) (hw : w ∈ L)
    (hp : p ∈ face L w) (hz : z ∈ face L w)
    (h₁ : maximizes (face L w) d p) (h₂ : maximizes (face L w) d z)
    (hd : ∀ s ⊆ short L, s.ncard ≤ 22 → d ∉ Submodule.span ℝ s) :
    24 ≤ (active L p ∩ active L z).ncard := by
  have hm := mid_face hp hz
  have hu := max_normal hc hm (mid_max h₁ h₂)
  rw [normals_active (face_active hw hm)] at hu
  have hn : 22 < (active L (mid p z) \ {0}).ncard :=
    lt_of_not_ge fun hle => hd _ (fun _ hx => active_short hc hm.1 hx.1) hle hu
  have hf := active_finite hc hm.1
  refine le_trans ?_ (Set.ncard_le_ncard (mid_active hp.1 hz.1)
    ((active_finite hc hp.1).inter_of_left _))
  rw [← Set.ncard_diff_singleton_add_one (active_zero _ _) hf]
  omega

end
end Leech24.Voronoi
