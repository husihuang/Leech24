import Leech24.RadialPlan

/-!
# The contribution of the weighted radial windows
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d x t : ℝ} {s : Bool}

open Frame
variable {i : ℕ} {l : List ℚ}

theorem zero_far (hi : i+l.length ≤ 21) (hd : 2 ≤ d) : weightSum d i l = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons u l ih =>
    rw [List.length_cons] at hi
    have hle : i ≤ 20 := by omega
    have ha : (i:ℝ) ≤ 20 := by exact_mod_cast hle
    rw [weightSum,ih (by omega),cut,max_eq_left (by linarith : (i:ℝ)-10*d ≤ 0),min_eq_right zero_le_one]
    ring

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

theorem windows_sum (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (hi : i+l.length ≤ 21) (hw : ∀ u ∈ l, 0 ≤ u) :
    ∃ y : ℝ, y ≤ 0 ∧ HasSum (fun v : L => weightSum |q v.val-8| i l * Window.diff (q v.val)) y := by
  induction l generalizing i with
  | nil => exact ⟨0,le_rfl,by simp only [weightSum,zero_mul]; exact hasSum_zero⟩
  | cons u l ih =>
    rw [List.length_cons] at hi
    obtain ⟨x,hx,hxs⟩ := Window.full_windows (by simp [Space,Ax]) hm hc (show i ≤ 20 by omega)
    obtain ⟨y,hy,hys⟩ := ih (i := i+1) (by omega) (fun z hz => hw z (by simp [hz]))
    have hu : 0 ≤ (u:ℝ) := by exact_mod_cast hw u (by simp)
    refine ⟨_,add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx) hy,?_⟩
    simpa only [weightSum,Window.W,Window.cutoff,cut,add_mul,mul_assoc] using
      (hxs.mul_left (u:ℝ)).add hys

end
end Leech24.Radial
