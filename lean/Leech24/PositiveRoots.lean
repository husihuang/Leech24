import Leech24.RootSystem

/-!
# Positive-root induction in both directions
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {L : Submodule ℤ Space} [DiscreteTopology L] {x y z u : Space} {n : ℕ}

def SimpleRoot (L : Submodule ℤ Space) [DiscreteTopology L] (x y : Space) :=
  ∀ z ∈ positive L x, y-z ∉ positive L x

def MaxRoot (L : Submodule ℤ Space) [DiscreteTopology L] (x y : Space) :=
  ∀ z ∈ positive L x, 0 ≤ ⟪y,z⟫

theorem Grading.sign (g : Grading L x n) (hy : y ∈ roots L) :
    y ∈ positive L x ∨ -y ∈ positive L x := by
  rcases lt_or_gt_of_ne (g.nonzero _ hy) with hh|hh
  · exact Or.inr (positive_mem.mpr ⟨root_neg hy,by rw [inner_neg_right]; linarith⟩)
  exact Or.inl (positive_mem.mpr ⟨hy,hh⟩)

theorem positive_distinct (hy : y ∈ positive L x) (hz : z ∈ positive L x) : y ≠ -z := by
  have hh := (positive_mem.mp hy).2
  intro he
  rw [he,inner_neg_right] at hh
  linarith [(positive_mem.mp hz).2]

theorem Grading.products (g : Grading L x n) (hy : y ∈ positive L x)
    (hz : z ∈ positive L x) (hne : y ≠ z) :
    ⟪y,z⟫ = -1 ∨ ⟪y,z⟫ = 0 ∨ ⟪y,z⟫ = 1 :=
  root_products g.even (positive_mem.mp hy).1 (positive_mem.mp hz).1 hne
    (positive_distinct hy hz)

theorem decompose (P : Space → Prop)
    (hs : ∀ y ∈ positive L x, SimpleRoot L x y → P y)
    (ha : ∀ y ∈ positive L x, ∀ z ∈ positive L x, P y → P z → P (y+z)) :
    ∀ y ∈ positive L x, P y := by
  intro y hy
  by_contra hh
  let bad := (positive L x).filter fun z => ¬ P z
  obtain ⟨v,hv,hm⟩ := bad.exists_min_image (fun z => ⟪x,z⟫)
    ⟨y,Finset.mem_filter.mpr ⟨hy,hh⟩⟩
  obtain ⟨hv,hno⟩ := Finset.mem_filter.mp hv
  refine hno (hs v hv ?_)
  intro z hz hw
  have hu := (positive_mem.mp hz).2
  have ht := (positive_mem.mp hw).2
  rw [inner_sub_right] at ht
  have hsmall (a) (ha : a ∈ positive L x) (he : ⟪x,a⟫ < ⟪x,v⟫) : P a :=
    Classical.byContradiction fun h => he.not_ge (hm a (Finset.mem_filter.mpr ⟨ha,h⟩))
  have hh' := ha _ hw _ hz (hsmall _ hw (by rw [inner_sub_right]; linarith)) (hsmall _ hz (by linarith))
  exact hno (by rwa [sub_add_cancel] at hh')

theorem Grading.ascend (g : Grading L x n) (P : Space → Prop)
    (hm : ∀ y ∈ positive L x, MaxRoot L x y → P y)
    (ha : ∀ y ∈ positive L x, ∀ z ∈ positive L x, P (y+z) → P y) :
    ∀ y ∈ positive L x, P y := by
  intro y hy
  by_contra hh
  let bad := (positive L x).filter fun z => ¬ P z
  obtain ⟨v,hv,hb⟩ := bad.exists_max_image (fun z => ⟪x,z⟫)
    ⟨y,Finset.mem_filter.mpr ⟨hy,hh⟩⟩
  obtain ⟨hv,hno⟩ := Finset.mem_filter.mp hv
  refine hno (hm _ hv ?_)
  intro z hz
  by_contra! hh'
  have hv' := positive_mem.mp hv
  have hz' := positive_mem.mp hz
  have hn : v ≠ z := fun he => by rw [← he,root_sq hv'.1] at hh'; norm_num at hh'
  have h₁ : ⟪v,z⟫ = -1 := by rcases g.products hv hz hn with h|h|h <;> linarith
  have h₂ : v+z ∈ positive L x := positive_mem.mpr ⟨root_add hv'.1 hz'.1 h₁,
    by rw [inner_add_right]; exact add_pos hv'.2 hz'.2⟩
  have h₃ := hb _ (Finset.mem_filter.mpr ⟨h₂,fun h => hno (ha _ hv _ hz h)⟩)
  rw [inner_add_right] at h₃
  linarith [hz'.2]

end
end Leech24.Cover
