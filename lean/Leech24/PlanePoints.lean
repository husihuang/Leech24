import Leech24.BinarySpan

/-!
# Listing the four elements of a binary plane
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G : Type*} [AddCommGroup G] [Binary G] {U V : AddSubgroup G}
variable {x y z u v t a b : G}
variable [Fintype G]

def points (U : AddSubgroup G) : Finset G := Finset.univ.filter (· ∈ U)

omit [Binary G] in
@[simp] theorem mem_points : x ∈ points U ↔ x ∈ U := by simp [points]

def Four (U : AddSubgroup G) := (points U).card = 4

theorem points_plane (x y : G) : points (plane x y) = {0,x,y,x+y} := by
  ext
  simp [mem_plane]

theorem plane_four (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    Four (plane x y) := by
  rw [Four,points_plane]
  have hn : x+y ≠ 0 := zero_iff.not.mpr hxy
  simp [Finset.card_insert_of_notMem,hx,hy,hxy,hx.symm,hy.symm,hn.symm]

theorem Four.identify (h : Four U) (hx : x ∈ U) (hy : y ∈ U)
    (hx' : x ≠ 0) (hy' : y ≠ 0) (hxy : x ≠ y) :
    points U = {0,x,y,x+y} := by
  rw [← points_plane]
  symm
  apply Finset.eq_of_subset_of_card_le _ (le_of_eq (h.trans (plane_four hx' hy' hxy).symm))
  intro t ht
  simp only [mem_points,mem_plane] at ht
  rw [mem_points]
  rcases ht with rfl|rfl|rfl|rfl
  · exact U.zero_mem
  · exact hx
  · exact hy
  exact U.add_mem hx hy

end
end Leech24.Short
