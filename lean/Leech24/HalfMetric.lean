import Leech24.GridCongruence

/-!
# Ordinary norms of half-codeword lifts and differences
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {u v : Space} {p k : ℤ} {c d : Word}

def DistanceEight (N : Submodule ℤ Space) :=
  ∀ c ∈ code N, c ≠ 0 → 8 ≤ wt c

def SelfOrth (N : Submodule ℤ Space) :=
  ∀ c ∈ code N, ∀ d ∈ code N, 2 ∣ meet c d

theorem norm_rep (c : Word) (z : ZVec) :
    4*q (half c+iv z) = (normNum (bits c + (z+z)):ℝ) := by
  rw [← iv_norm,← double_rep,q_double]

theorem norm_rep_lower (c : Word) (z : ZVec) :
    (wt c:ℝ) ≤ 4*q (half c+iv z) := by
  rw [norm_rep,Int.cast_le,wt,tot_eq,normNum_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  rcases bits_cases c i with h|h
  · rw [h]; exact sq_nonneg _
  · rw [h]
    rcases le_or_gt 0 (z i) with hl|hl
    · nlinarith
    · have : z i ≤ -1 := by omega
      nlinarith

theorem norm_rep_formula (c : Word) (z : ZVec) :
    4*q (half c+iv z) = (wt c:ℝ) + 4*((dot (bits c) z + normNum z:ℤ):ℝ) := by
  rw [norm_rep,normNum_twice,show normNum (bits c) = wt c from bits_self _]
  push_cast
  rfl

theorem norm_rep_integer (hc : 4 ∣ wt c) (z : ZVec) : integral (q (half c+iv z)) := by
  obtain ⟨t,ht⟩ := hc
  have he := norm_rep_formula c z
  rw [ht] at he
  push_cast at he
  refine ⟨t+dot (bits c) z+normNum z,?_⟩
  push_cast
  linarith

theorem norm_rep_min (hN : ExactGrid N) (hd : DistanceEight N) {z : ZVec}
    (hz : half c+iv z ∈ N) (hn : half c+iv z ≠ 0) : 2 ≤ q (half c+iv z) := by
  by_cases h : c = 0
  · subst c; rw [half_zero,zero_add] at *
    exact grid_min _ ((iv_grid _).mpr ((hN z).mp hz)) hn
  · have hv : 8 ≤ wt c := hd c ⟨z,hz⟩ h
    linarith [norm_rep_lower c z,show (8:ℝ) ≤ wt c by exact_mod_cast hv]

theorem half_sub (c d : Word) : half c - half d =
    half (c+d) + iv (carry c d - bits d) := by
  rw [map_sub,← half_double d]
  have := half_add c d
  calc
    _ = (half c + half d) - (half d + half d) := by abel
    _ = _ := by rw [this]; abel

theorem fiber_diff {g : Space} {c d : code N}
    (hu : fiber g k c u) (hv : fiber g k d v) :
    ∃ z, u-v = half (c.val+d.val)+iv z := by
  obtain ⟨a,ha⟩ := hu.2
  obtain ⟨b,hb⟩ := hv.2
  refine ⟨carry c.val d.val - bits d.val + (a-b),?_⟩
  rw [ha,hb,map_add,map_sub iv a b,← add_assoc,← half_sub]
  abel

theorem half_min (hN : ExactGrid N) (hd : DistanceEight N) (hu : u ∈ N)
    (h₂ : u+u ∈ grid) (hn : u ≠ 0) : 2 ≤ q u := by
  obtain ⟨z,hz,_⟩ := grid_iff.mp h₂
  obtain ⟨a,rfl⟩ := half_from_double hz
  exact norm_rep_min hN hd hu hn

end
end Leech24.Frame
