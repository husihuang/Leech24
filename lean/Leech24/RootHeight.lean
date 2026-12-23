import Leech24.PositiveRoots

/-!
# The positive-root sum is a height functional
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {L : Submodule ℤ Space} [DiscreteTopology L] {x y z u : Space} {n : ℕ}

def reflect (y z : Space) := z - ⟪y,z⟫ • y

theorem reflect_inner (hy : y ∈ roots L) (z : Space) :
    ⟪y,reflect y z⟫ = -⟪y,z⟫ := by
  rw [reflect,inner_sub_right,real_inner_smul_right,root_sq hy]
  ring

theorem reflect_twice (hy : y ∈ roots L) (z : Space) : reflect y (reflect y z) = z := by
  rw [reflect,reflect_inner hy,neg_smul,sub_neg_eq_add,reflect,sub_add_cancel]

theorem Grading.reflect_simple (g : Grading L x n) (hy : y ∈ positive L x)
    (hs : SimpleRoot L x y) (hz : z ∈ (positive L x).erase y) :
    reflect y z ∈ (positive L x).erase y := by
  obtain ⟨hne,hz⟩ := Finset.mem_erase.mp hz
  have hh := positive_mem.mp hy
  have ht := positive_mem.mp hz
  apply Finset.mem_erase.mpr
  constructor
  · intro he
    have ha := reflect_inner hh.1 z
    rw [he,root_sq hh.1] at ha
    rcases g.products hy hz hne.symm with h|h|h <;> linarith
  rcases g.products hy hz hne.symm with h|h|h
  · rw [reflect,h,neg_smul,one_smul,sub_neg_eq_add,add_comm]
    exact positive_mem.mpr ⟨root_add hh.1 ht.1 h,
      by rw [inner_add_right]; exact add_pos hh.2 ht.2⟩
  · rwa [reflect,h,zero_smul,sub_zero]
  rw [reflect,h,one_smul]
  have hm := root_sub ht.1 hh.1 ((real_inner_comm y z).trans h)
  exact (g.sign hm).resolve_right fun ha => hs z hz (by rwa [neg_sub] at ha)

def rho (L : Submodule ℤ Space) [DiscreteTopology L] (x : Space) : Space :=
  (1/2:ℝ) • ∑ y ∈ positive L x, y

theorem height_sum (L : Submodule ℤ Space) [DiscreteTopology L] (x y : Space) :
    2 * ⟪y,rho L x⟫ = ∑ z ∈ positive L x, ⟪y,z⟫ := by
  rw [rho,real_inner_smul_right,inner_sum]; ring

theorem Grading.simple_height (g : Grading L x n) (hy : y ∈ positive L x)
    (hs : SimpleRoot L x y) : ⟪y,rho L x⟫ = 1 := by
  let s := (positive L x).erase y
  have ht := (positive_mem.mp hy).1
  have he : (∑ z ∈ s, ⟪y,z⟫) = ∑ z ∈ s, -⟪y,z⟫ := by
    refine Finset.sum_bij' (fun z _ => reflect y z) (fun z _ => reflect y z)
      (fun _ hz => g.reflect_simple hy hs hz) (fun _ hz => g.reflect_simple hy hs hz)
      (fun _ _ => reflect_twice ht _) (fun _ _ => reflect_twice ht _)
      (fun z _ => by rw [reflect_inner ht,neg_neg])
  rw [Finset.sum_neg_distrib] at he
  have hf := height_sum L x y
  rw [← Finset.add_sum_erase _ _ hy,root_sq ht] at hf
  unfold s at he
  linarith

theorem Grading.height (g : Grading L x n) (hy : y ∈ positive L x) :
    1 ≤ ⟪y,rho L x⟫ ∧ ⟪y,rho L x⟫ ≤ ⟪x,y⟫ := by
  refine decompose (L := L) (x := x) (fun v => 1 ≤ ⟪v,rho L x⟫ ∧ ⟪v,rho L x⟫ ≤ ⟪x,v⟫)
    (fun v hv hs => ?_) (fun v _ w _ hv hw => ?_) y hy
  all_goals dsimp only
  · rw [g.simple_height hv hs]
    exact ⟨le_rfl,(g.range _ hv).1⟩
  rw [inner_add_left,inner_add_right]
  exact ⟨by linarith [hv.1,hw.1],add_le_add hv.2 hw.2⟩

end
end Leech24.Cover
