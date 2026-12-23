import Leech24.ShellOuter
import Leech24.ModelVolume

/-!
# 196560 distinct vectors in the first shell of any Golay model
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Shell
open Real
variable {C : BCode} {s t : Finset Ax} {c d : Word} {i j : Ax} {x y : Space}

def sphere (h : Golay C) (r : ℝ) : Finset Space :=
  ((finite_balls h.lattice r).toFinset.filter fun x => q x = r)

theorem mem_sphere {h : Golay C} {r : ℝ} : x ∈ sphere h r ↔ x ∈ h.lattice ∧ q x = r := by
  simp [sphere,and_assoc]
  exact fun _ he => he.le

theorem neg_mem {h : Golay C} {r : ℝ} (hx : x ∈ sphere h r) : -x ∈ sphere h r :=
  mem_sphere.mpr ⟨h.lattice.neg_mem (mem_sphere.mp hx).1,(q_neg _).trans (mem_sphere.mp hx).2⟩

attribute [local irreducible] pairsIn

theorem pairs_info (hx : x ∈ pairs) :
    ∃ z, 2 ∣ tot z ∧ x = half 0 + iv z ∧ q x = 2 := by
  rw [pairs] at hx
  exact pairs_mem (x := x) (w := Finset.univ) hx

attribute [local irreducible] pairs

def innerList (h : Golay C) := pairs ∪ octads h

theorem innerList_card (h : Golay C) : (innerList h).card = 98256 := by
  have hd : Disjoint pairs (octads h) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨z,_,he,_⟩ := pairs_info ha
    obtain ⟨c,_,hne,w,_,hw,_⟩ := octads_mem hb
    exact hne (half_rep_eq (hw.symm.trans he))
  rw [innerList,Finset.card_union_of_disjoint hd,pairs_card,octads_card]

theorem innerList_mem {h : Golay C} (hx : x ∈ innerList h) : Inner C x ∧ q x = 2 := by
  rw [innerList,Finset.mem_union] at hx
  rcases hx with ha|hb
  · obtain ⟨z,hz,he,hq⟩ := pairs_info ha
    exact ⟨⟨0,C.zero_mem,z,hz,he⟩,hq⟩
  obtain ⟨c,hc,_,z,hz,he,hq⟩ := octads_mem hb
  exact ⟨⟨_,hc,z,hz,he⟩,hq⟩

def firstList (h : Golay C) := (innerList h ∪ outers C).image fun x => √2 • x

theorem firstList_card (h : Golay C) : (firstList h).card = 196560 := by
  have hd : Disjoint (innerList h) (outers C) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨c,_,z,_,he⟩ := (innerList_mem ha).1
    obtain ⟨d,_,w,_,hw⟩ := (outers_mem h hb).1
    exact mixed_cosets _ _ _ _ (he.symm.trans hw)
  rw [firstList,Finset.card_image_of_injective _ scale_inj,
    Finset.card_union_of_disjoint hd,innerList_card,outers_card h]

theorem firstList_subset (h : Golay C) : firstList h ⊆ sphere h 4 := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have hh : x ∈ Model C ∧ q x = 2 := by
    rcases Finset.mem_union.mp hx with ha|hb
    · exact ⟨Or.inl (innerList_mem ha).1,(innerList_mem ha).2⟩
    exact ⟨Or.inr (outers_mem h hb).1,(outers_mem h hb).2⟩
  exact mem_sphere.mpr ⟨⟨x,hh.1,rfl⟩,by rw [q_smul,Real.sq_sqrt (by norm_num),hh.2]; norm_num⟩

theorem lower_card (h : Golay C) : 196560 ≤ (sphere h 4).card :=
  (firstList_card h) ▸ Finset.card_le_card (firstList_subset h)

end Shell

end
end Leech24.Frame
