import Leech24.Bands

/-!
# The twenty window weights are affine between consecutive breakpoints
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d x t : ℝ} {s : Bool}

variable {i : ℕ} {l : List ℚ}

def clearCut (i : ℕ) (a b : ℚ) : Bool :=
  decide ((i:ℚ) ≤ 10*a) || decide (10*b ≤ (i:ℚ)-1) ||
    (decide ((i:ℚ)-1 ≤ 10*a) && decide (10*b ≤ (i:ℚ)))

def ramp (i : ℕ) (a b : ℚ) : Aff :=
  if (i:ℚ) ≤ 10*a then ⟨0,0⟩ else if 10*b ≤ (i:ℚ)-1 then ⟨1,0⟩ else ⟨i,-10⟩

theorem ramp_ok (h : InBand g a b d) (hc : clearCut i a b = true) :
    (ramp i a b).val d = cut i d := by
  simp only [clearCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [ramp,cut]
  split
  next he =>
    have hle : (i:ℝ) ≤ 10*(a:ℝ) := by exact_mod_cast he
    rw [max_eq_left (by linarith [h.lo] : (i:ℝ)-10*d ≤ 0),min_eq_right zero_le_one]
    simp
  next he =>
    split
    next hn =>
      have hle : 10*(b:ℝ) ≤ (i:ℝ)-1 := by exact_mod_cast hn
      rw [min_eq_left (le_max_of_le_right (by linarith [h.hi] : 1 ≤ (i:ℝ)-10*d))]
      simp [Aff.val]
    next hn =>
      have hr := hc.resolve_left (not_or.mpr ⟨he,hn⟩)
      have hl : (i:ℝ)-1 ≤ 10*(a:ℝ) := by exact_mod_cast hr.1
      have hu : 10*(b:ℝ) ≤ (i:ℝ) := by exact_mod_cast hr.2
      rw [max_eq_right (by linarith [h.hi] : 0 ≤ (i:ℝ)-10*d),
        min_eq_right (by linarith [h.lo] : (i:ℝ)-10*d ≤ 1)]
      simp [Aff.val,sub_eq_add_neg]

def weightSum (d : ℝ) (i : ℕ) : List ℚ → ℝ
  | [] => 0
  | u::l => u*cut i d + weightSum d (i+1) l

def ramps (a b : ℚ) (i : ℕ) : List ℚ → Aff
  | [] => ⟨0,0⟩
  | u::l => ((ramp i a b).mul u).add (ramps a b (i+1) l)

def checkRamps (a b : ℚ) (i : ℕ) : List ℚ → Bool
  | [] => true
  | _::l => clearCut i a b && checkRamps a b (i+1) l

theorem ramps_ok (h : InBand g a b d) (hc : checkRamps a b i l = true) :
    (ramps a b i l).val d = weightSum d i l := by
  induction l generalizing i with
  | nil => simp [ramps,weightSum]
  | cons u l ih =>
    rw [checkRamps,Bool.and_eq_true] at hc
    rw [ramps,Aff.val_add,Aff.val_mul,ramp_ok h hc.1,ih hc.2,weightSum]

end
end Leech24.Radial
