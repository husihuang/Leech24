import Leech24.ActualRates

/-!
# Orientations for every allowed residue, including empty blocks
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {r : ZVec}

theorem choose_orientation {p : ℤ} {D : Parts}
    (he : ∀ i, p ∣ r i - D.labels p i ∨ p ∣ r i + D.labels p i) :
    ∃ σ, Oriented p r (D.labels p) σ := by
  let σ := Finset.univ.filter (fun i => ¬ p ∣ r i - D.labels p i)
  refine ⟨σ,fun i => ?_⟩
  by_cases h : p ∣ r i - D.labels p i
  · simp [turn,σ,h]
  simpa [turn,σ,h] using (he i).resolve_left h

def parts3 (r : ZVec) : Parts :=
  let A := Finset.univ.filter fun i => 3 ∣ r i
  ⟨A,Aᶜ,∅,disjoint_compl_right,by simp,by simp⟩

theorem orient_three (r : ZVec) : ∃ σ, Oriented 3 r ((parts3 r).labels 3) σ := by
  apply choose_orientation
  intro i
  by_cases h : 3 ∣ r i
  · left; simp [parts3,Parts.labels,shiftLabel,h]
  · simp [parts3,Parts.labels,shiftLabel,h]
    omega

theorem size_three (r : ZVec) :
    (parts3 r).sizes = (24-(parts3 r).B.card,(parts3 r).B.card,0) := by
  have hh := (parts3 r).sizes_sum
  have he : (parts3 r).C.card = 0 := rfl
  change (parts3 r).A.card + (parts3 r).B.card + (parts3 r).C.card = 24 at hh
  unfold Parts.sizes
  rw [he,show (parts3 r).A.card = 24-(parts3 r).B.card by omega]

def residues7 (r : ZVec) (j : ℤ) :=
  Finset.univ.filter fun i => 7 ∣ r i-j ∨ 7 ∣ r i+j

def parts7 (r : ZVec) : Parts :=
  let A := residues7 r 1
  let B := residues7 r 2
  ⟨A,B,(A ∪ B)ᶜ,by
    apply Finset.disjoint_left.mpr
    intro i
    simp only [A,B,residues7,Finset.mem_filter,Finset.mem_univ,true_and]
    omega,disjoint_compl_right,sup_compl_eq_top⟩

theorem orient_seven (hr : ∀ i, ¬7 ∣ r i) :
    ∃ σ, Oriented 7 r ((parts7 r).labels 7) σ := by
  apply choose_orientation
  intro i
  have hx := hr i
  simp [parts7,Parts.labels,shiftLabel,residues7]
  split_ifs <;> omega

end
end Leech24.Frame
