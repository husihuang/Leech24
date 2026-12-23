import Leech24.CyclicLift

/-!
# Integral roots, their signs and the lifted grading
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {L : Submodule ℤ Space} [DiscreteTopology L] {x y z u : Space} {n : ℕ}

def roots (L : Submodule ℤ Space) [DiscreteTopology L] :=
  (finite_balls L 2).toFinset.filter fun x => q x = 2

theorem root_mem : y ∈ roots L ↔ y ∈ L ∧ q y = 2 := by
  simp [roots,and_assoc]
  exact fun _ he => he.le

theorem root_neg (hy : y ∈ roots L) : -y ∈ roots L := by
  obtain ⟨hy,hq⟩ := root_mem.mp hy
  exact root_mem.mpr ⟨L.neg_mem hy,by rwa [q_neg]⟩

theorem root_sq (hy : y ∈ roots L) : ⟪y,y⟫ = 2 := by
  rw [real_inner_self_eq_norm_sq,← q,(root_mem.mp hy).2]

theorem root_products (he : EvenSq (L : Set Space)) (hy : y ∈ roots L)
    (hz : z ∈ roots L) (hne : y ≠ z) (ho : y ≠ -z) :
    ⟪y,z⟫ = -1 ∨ ⟪y,z⟫ = 0 ∨ ⟪y,z⟫ = 1 := by
  obtain ⟨hy,h₁⟩ := root_mem.mp hy
  obtain ⟨hz,h₂⟩ := root_mem.mp hz
  have hl := even_minimum he _ (L.add_mem hy hz) (fun ha => ho (eq_neg_of_add_eq_zero_left ha))
  have hu := even_minimum he _ (L.sub_mem hy hz) (sub_ne_zero.mpr hne)
  rw [q_add] at hl
  rw [q_sub] at hu
  obtain ⟨k,hk⟩ := he.self_dual_subset hy _ hz
  have ht : -1 ≤ k := by exact_mod_cast (show (-1:ℝ) ≤ k by linarith)
  have ht' : k ≤ 1 := by exact_mod_cast (show (k:ℝ) ≤ 1 by linarith)
  rw [hk]; interval_cases k <;> norm_num

theorem root_add (hy : y ∈ roots L) (hz : z ∈ roots L) (he : ⟪y,z⟫ = -1) :
    y+z ∈ roots L := by
  obtain ⟨hy,h₁⟩ := root_mem.mp hy
  obtain ⟨hz,h₂⟩ := root_mem.mp hz
  exact root_mem.mpr ⟨L.add_mem hy hz,by rw [q_add,h₁,h₂,he]; norm_num⟩

theorem root_sub (hy : y ∈ roots L) (hz : z ∈ roots L) (he : ⟪y,z⟫ = 1) :
    y-z ∈ roots L := by
  rw [sub_eq_add_neg]
  exact root_add hy (root_neg hz) (by rw [inner_neg_right,he])

def positive (L : Submodule ℤ Space) [DiscreteTopology L] (x : Space) :=
  (roots L).filter fun y => 0 < ⟪x,y⟫

theorem positive_mem : y ∈ positive L x ↔ y ∈ roots L ∧ 0 < ⟪x,y⟫ := Finset.mem_filter

structure Grading (L : Submodule ℤ Space) [DiscreteTopology L] (x : Space) (n : ℕ) : Prop where
  even : EvenSq (L : Set Space)
  nonzero : ∀ y ∈ roots L, ⟪x,y⟫ ≠ 0
  range : ∀ y ∈ positive L x, 1 ≤ ⟪x,y⟫ ∧ ⟪x,y⟫ ≤ n-1

variable {C : BCode} {h : Golay C} {c : Space}

theorem Lift.grading (a : Lift h.lattice c n x) (e : Primitive h.lattice c n)
    [DiscreteTopology (neighbor h.lattice c)] : Grading (neighbor h.lattice c) x n := by
  have hn (y) (hy : y ∈ roots (neighbor h.lattice c)) (j : ℤ) :
      ⟪x,y⟫ ≠ n*j := by
    intro hh
    obtain ⟨hy,hq⟩ := root_mem.mp hy
    have h₁ := a.divisible e hy hh
    have h₂ := min_lattice h _ h₁ (by intro he; rw [he,q_zero] at hq; norm_num at hq)
    linarith
  refine ⟨e.neighbor_even,fun y hy => by simpa using hn y hy 0,fun y hy => ?_⟩
  obtain ⟨hy,hl⟩ := positive_mem.mp hy
  have ht : ⟪x,y⟫ ≠ n := by simpa using hn y hy 1
  obtain ⟨hy,hq⟩ := root_mem.mp hy
  have hu := lt_of_le_of_ne (a.bound _ hy hq).2 ht
  obtain ⟨k,hk⟩ := neighbor_mem.mp hy
  obtain ⟨j,hj⟩ := a.value hk
  have hi : ⟪x,y⟫ = ((k+(n:ℤ)*j:ℤ):ℝ) := by push_cast; exact hj
  rw [hi] at hl hu ⊢
  have hl' : 0 < k + (n:ℤ)*j := by exact_mod_cast hl
  have hu' : k + (n:ℤ)*j < (n:ℤ) := by exact_mod_cast hu
  constructor
  · exact_mod_cast (show 1 ≤ k + (n:ℤ)*j by omega)
  rw [le_sub_iff_add_le]
  exact_mod_cast (show k + (n:ℤ)*j + 1 ≤ (n:ℤ) by omega)

end
end Leech24.Cover
