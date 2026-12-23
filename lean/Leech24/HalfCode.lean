import Leech24.BinaryWords

/-!
# The binary code defined by existence of a lift, without a parity choice
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def half (c : Word) := (1/2:ℝ) • iv (bits c)

@[simp] theorem half_zero : half 0 = 0 := by simp [half]

theorem half_double (c : Word) : half c + half c = iv (bits c) := by
  rw [half,← two_smul ℝ,smul_smul]
  norm_num

theorem half_add (c d : Word) : half c + half d = half (c+d) + iv (carry c d) := by
  unfold half
  rw [← smul_add,← map_add,← bits_add,map_add,map_add,smul_add,
    ← two_smul ℝ,smul_smul]
  norm_num

theorem twice_inj {x y : Space} (h : x+x = y+y) : x = y := by
  rw [← two_smul ℝ,← two_smul ℝ] at h
  exact smul_right_injective Space (by norm_num : (2:ℝ) ≠ 0) h

theorem half_from_double {x : Space} {u : ZVec} (hu : x+x = iv u) :
    ∃ z, x = half (red u) + iv z := by
  obtain ⟨z,hz⟩ := split_red u
  refine ⟨z,twice_inj ?_⟩
  rw [hu,add_add_add_comm,half_double,← map_add,← map_add,← hz]

theorem half_unique {c d : Word} {z : ZVec} (h : half c-half d = iv z) : c = d := by
  have hu : bits c - bits d = z+z := by
    apply iv_injective
    rw [map_sub,map_add,← half_double,← half_double,← h]
    abel
  simpa using (red_eq.mpr ⟨z,hu⟩)

theorem half_rep_unique {c d : Word} {z w v : ZVec}
    (h : (half c+iv z)-(half d+iv w) = iv v) : c = d := by
  apply half_unique (z := v-z+w)
  rw [map_add,map_sub,← h]
  abel

variable {N : Submodule ℤ Space} {c d : Word} {v w : ZVec}

theorem add_reps (h₁ : half c + iv v ∈ N) (h₂ : half d + iv w ∈ N) :
    half (c+d) + iv (v+w+carry c d) ∈ N := by
  have h := N.add_mem h₁ h₂
  rw [add_add_add_comm,half_add] at h
  rw [map_add,map_add]
  convert h using 1
  abel

def code (N : Submodule ℤ Space) : Submodule (ZMod 2) Word where
  carrier := {c | ∃ z, half c + iv z ∈ N}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro c d ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨_,add_reps hv hw⟩
  smul_mem' := by
    intro a x hx
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with h|h
    · rw [h,zero_smul]; exact ⟨0,by simp⟩
    · rw [h,one_smul]; exact hx

theorem mem_code : c ∈ code N ↔ ∃ z, half c + iv z ∈ N := Iff.rfl

theorem double_rep (c : Word) (z : ZVec) :
    half c + iv z + (half c + iv z) = iv (bits c + (z+z)) := by
  rw [add_add_add_comm,half_double,map_add,map_add]

theorem ExactGrid.even_wt (hN : ExactGrid N) (hc : c ∈ code N) : 2 ∣ wt c := by
  obtain ⟨z,hz⟩ := mem_code.mp hc
  have he := N.add_mem hz hz
  rw [double_rep,hN,map_add,map_add] at he
  unfold wt
  omega

theorem ExactGrid.coded_double (hN : ExactGrid N) (hc : c ∈ code N) (z : ZVec) :
    half c + iv z + (half c + iv z) ∈ grid := by
  rw [double_rep,iv_grid,map_add,map_add]
  have hh := hN.even_wt hc
  unfold wt at hh
  omega

end
end Leech24.Frame
