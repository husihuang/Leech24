import Leech24.CutIndicators

/-!
# Selected moments for a vector of squared length 4
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {m j₀ : ℕ} {u : Space}

theorem cut4_0 (hw : w ∈ Standard.Λ) (hq : q w = 4) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 0 w z * ⟪z,v⟫^0) =
      93150/196560 := by
  have he : mean4 (fun z => selectDot 0 w z * ⟪z,v⟫^0) =
      (64/64) * M w v (2*0) (2*0) +
      (-84/64) * M w v (2*1) (2*0) +
      (21/64) * M w v (2*2) (2*0) +
      (-1/64) * M w v (2*3) (2*0) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    rcases case_four hz hw hq ho with ⟨k,he,hl,hu⟩|⟨he|he,hz⟩
    · interval_cases k <;> norm_num [selectDot,transverse,he]
    all_goals norm_num [selectDot,he,hz]
  rw [he,M_even ho hq 0 0 (by decide),
    M_even ho hq 1 0 (by decide),
    M_even ho hq 2 0 (by decide),
    M_even ho hq 3 0 (by decide)]
  norm_num [mixedConst,radialCoeff]

theorem cut4_4 (hw : w ∈ Standard.Λ) (hq : q w = 4) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 0 w z * ⟪z,v⟫^4) =
      (93150/196560)*(48/(23*25))*q v^2 := by
  have he : mean4 (fun z => selectDot 0 w z * ⟪z,v⟫^4) =
      (4/4) * M w v (2*0) (2*2) +
      (-5/4) * M w v (2*1) (2*2) +
      (1/4) * M w v (2*2) (2*2) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    rcases case_four hz hw hq ho with ⟨k,he,hl,hu⟩|⟨he|he,hz⟩
    · interval_cases k <;> norm_num [selectDot,transverse,he] <;> ring
    all_goals norm_num [selectDot,he,hz]
  rw [he,M_even ho hq 0 2 (by decide),
    M_even ho hq 1 2 (by decide),
    M_even ho hq 2 2 (by decide)]
  norm_num [mixedConst,radialCoeff]
  ring

theorem cut4_6 (hw : w ∈ Standard.Λ) (hq : q w = 4) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 0 w z * ⟪z,v⟫^6) =
      (93150/196560)*(48/(23*25))*(20/27)*q v^3 := by
  have he : mean4 (fun z => selectDot 0 w z * ⟪z,v⟫^6) =
      (4/4) * M w v (2*0) (2*3) +
      (-5/4) * M w v (2*1) (2*3) +
      (1/4) * M w v (2*2) (2*3) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    rcases case_four hz hw hq ho with ⟨k,he,hl,hu⟩|⟨he|he,hz⟩
    · interval_cases k <;> norm_num [selectDot,transverse,he] <;> ring
    all_goals norm_num [selectDot,he,hz]
  rw [he,M_even ho hq 0 3 (by decide),
    M_even ho hq 1 3 (by decide),
    M_even ho hq 2 3 (by decide)]
  norm_num [mixedConst,radialCoeff]
  ring

end
end Leech24.Rigidity
