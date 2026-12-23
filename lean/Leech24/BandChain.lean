import Leech24.DensityBand

/-!
# Exhausting each half of the permitted range
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d x t : ℝ} {s : Bool}

variable {v : ℚ} {f : Band → Bool} {l : List ℚ}

def chain (f : Band → Bool) (s : Bool) (v a : ℚ) : List ℚ → Bool
  | [] => decide (v ≤ a)
  | b::l => f ⟨s,a,b⟩ && chain f s v b l

def fullChain (f : Band → Bool) (s : Bool) (v a : ℚ) (l : List ℚ) :=
  decide (5*a < v) && chain f s v a l

theorem chain_ok (hc : chain f s v a l = true)
    (ha : (a:ℝ) ≤ d) (hv : d < (v:ℝ)) :
    ∃ i j : ℚ, f ⟨s,i,j⟩ = true ∧ (i:ℝ) ≤ d ∧ d < (j:ℝ) := by
  induction l generalizing a with
  | nil =>
    rw [chain,decide_eq_true_eq] at hc
    exact False.elim (not_lt.mpr (by exact_mod_cast hc : (v:ℝ) ≤ a) (ha.trans_lt hv))
  | cons b l ih =>
    rw [chain,Bool.and_eq_true] at hc
    rcases lt_or_ge d (b:ℝ) with h|h
    · exact ⟨a,b,hc.1,ha,h⟩
    exact ih hc.2 h

theorem last_band (he : (a:ℝ) < (v:ℝ)) (hc : chain f s v a l = true) :
    ∃ i j : ℚ, f ⟨s,i,j⟩ = true ∧ (i:ℝ) < v ∧ (v:ℝ) ≤ j := by
  induction l generalizing a with
  | nil =>
    rw [chain,decide_eq_true_eq] at hc
    exact False.elim (not_lt.mpr (by exact_mod_cast hc : (v:ℝ) ≤ a) he)
  | cons b l ih =>
    rw [chain,Bool.and_eq_true] at hc
    rcases le_or_gt (v:ℝ) (b:ℝ) with h|h
    · exact ⟨a,b,hc.1,he,h⟩
    exact ih h hc.2

theorem full_ok (hg : 0 ≤ g) (hc : fullChain f s v g l = true)
    (hd : (g:ℝ) ≤ d) (hv : d ≤ (v:ℝ)) :
    ∃ i j : ℚ, f ⟨s,i,j⟩ = true ∧ InBand g i j d := by
  rw [fullChain,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hv.eq_or_lt with he|hl
  · subst d
    have hg' : 0 ≤ (g:ℝ) := by exact_mod_cast hg
    have hlt : 5*(g:ℝ) < v := by exact_mod_cast hc.1
    obtain ⟨i,j,hi,hj,hk⟩ := last_band (by linarith : (g:ℝ) < v) hc.2
    exact ⟨i,j,hi,hj.le,hk,Or.inr hlt⟩
  obtain ⟨i,j,hi,hj,hk⟩ := chain_ok hc.2 hd hl
  exact ⟨i,j,hi,hj,hk.le,Or.inl hk⟩

end
end Leech24.Radial
