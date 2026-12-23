import Leech24.ShortBlock

/-!
# Zero and repeated check columns as genuine projected words
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def checkVec (r : Finset Ax) (i : Ax) : r → ZMod 2 :=
  fun j => if j.val = i then 1 else 0
def checkCol (C : BCode) (r : Finset Ax) (i : Ax) : Syndrome C r :=
  syndrome C r (checkVec r i)

variable {C : BCode} {r : Finset Ax} {i j : Ax}

theorem zero_check (hi : i ∈ r) (h : checkCol C r i = 0) :
    ∃ c ∈ C, supp c ∩ r = {i} := by
  obtain ⟨c,hc,he⟩ := syndrome_zero.mp h
  refine ⟨c,hc,?_⟩
  ext k
  rw [Finset.mem_inter,coord_supp,Finset.mem_singleton]
  by_cases hk : k ∈ r
  · rw [show c k = _ from he ⟨k,hk⟩]
    simp [checkVec,hk]
  · have hn : k ≠ i := by rintro rfl; exact hk hi
    simp [hk,hn]

theorem equal_check (hi : i ∈ r) (hj : j ∈ r) (hn : i ≠ j)
    (h : checkCol C r i = checkCol C r j) :
    ∃ c ∈ C, supp c ∩ r = {i,j} := by
  have hz : syndrome C r (checkVec r i - checkVec r j) = 0 := by
    rw [map_sub]; exact sub_eq_zero.mpr h
  obtain ⟨c,hc,he⟩ := syndrome_zero.mp hz
  refine ⟨c,hc,?_⟩
  ext k
  rw [Finset.mem_inter,coord_supp,Finset.mem_insert,Finset.mem_singleton]
  by_cases hk : k ∈ r
  · rw [show c k = _ from he ⟨k,hk⟩]
    by_cases ha : k = i
    · subst k; simp [checkVec,hn,hi]
    by_cases hb : k = j
    · subst k; simp [checkVec,Ne.symm hn,hj]
    simp [checkVec,ha,hb]
  · have ha : k ≠ i := by rintro rfl; exact hk hi
    have hb : k ≠ j := by rintro rfl; exact hk hj
    simp [hk,ha,hb]

theorem at_least_two {X : Type*} [Finite X] {a b : X} (h : a ≠ b) : 2 ≤ Nat.card X := by
  letI : Fintype X := Fintype.ofFinite X
  classical
  have ht := Finset.card_le_univ ({a,b} : Finset X)
  rwa [Nat.card_eq_fintype_card,← Finset.card_pair h]

theorem unique_nonzero {X : Type*} [Finite X] [Zero X] {a b : X} (h : Nat.card X ≤ 2)
    (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  by_contra hn
  letI : Fintype X := Fintype.ofFinite X
  have ht := Finset.card_le_univ ({a,b,0} : Finset X)
  rw [Finset.card_insert_of_notMem (by simp [hn,ha]),Finset.card_pair hb] at ht
  rw [Nat.card_eq_fintype_card] at h
  omega

theorem at_least_one (X : Type*) [Finite X] [Nonempty X] : 1 ≤ Nat.card X :=
  Nat.card_pos

end
end Leech24.Frame
