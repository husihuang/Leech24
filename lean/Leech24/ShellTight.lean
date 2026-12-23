import Leech24.SharpEnergy

/-!
# Equality in the sharp bound and the vanishing harmonic energies
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Shell
open Real
variable {C : BCode} {s t : Finset Ax} {c d : Word} {i j : Ax} {x y : Space}

open Zonal

def energy (h : Golay C) (k : ℕ) :=
  ∑ x ∈ sphere h 4, ∑ y ∈ sphere h 4, kernel k ⟪unitPt x,unitPt y⟫

theorem energy_pos (h : Golay C) (k : ℕ) : 0 ≤ energy h k :=
  kernel_sum _ unitPt (fun _ hx => unit_q hx) k

theorem energy_eq (h : Golay C) :
    (sphere h 4).card * (196560:ℝ) =
      (sphere h 4).card * ((sphere h 4).card:ℝ) +
      1495/17*energy h 2 + 55775/34*energy h 4 + 1352377/114*energy h 6 +
      1942304/51*energy h 8 + 15052856/323*energy h 10 := by
  have hh := Finset.sum_congr (s₁ := sphere h 4) rfl (fun _ hx => sharp_row hx)
  simp only [expansion,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simpa only [energy,Finset.sum_const,nsmul_eq_mul,mul_one] using hh.symm

theorem energy_tight (h : Golay C) :
    (sphere h 4).card = 196560 ∧ energy h 2 = 0 ∧ energy h 4 = 0 ∧ energy h 6 = 0 ∧
      energy h 8 = 0 ∧ energy h 10 = 0 := by
  have hh := energy_eq h
  have hp := energy_pos h 2
  have hq := energy_pos h 4
  have hr := energy_pos h 6
  have hs := energy_pos h 8
  have ht := energy_pos h 10
  have hl : (196560:ℝ) ≤ (sphere h 4).card := by exact_mod_cast lower_card h
  have hh' : ((sphere h 4).card:ℝ) = 196560 := by nlinarith
  refine ⟨by exact_mod_cast hh',?_⟩
  rw [hh'] at hh
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem first_card (h : Golay C) : (sphere h 4).card = 196560 := (energy_tight h).1

theorem first_classification (h : Golay C) : sphere h 4 = firstList h :=
  (Finset.eq_of_subset_of_card_le (firstList_subset h)
    (by rw [firstList_card,first_card])).symm

end Shell

end
end Leech24.Frame
