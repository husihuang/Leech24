import Leech24.CutIndicators

/-!
# Selected moments for a vector of squared length 6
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

theorem cut6_0 (hw : w ∈ Standard.Λ) (hq : q w = 6) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 1 w z * (transverse w v z)^0) =
      97200/196560 := by
  have he : mean4 (fun z => selectDot 1 w z * (transverse w v z)^0) =
      (36/24) * M w v (2*1) (2*0) +
      (-13/24) * M w v (2*2) (2*0) +
      (1/24) * M w v (2*3) (2*0) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    obtain ⟨k,he,hl,hu⟩ := short_range (r := 3) hz hw (by norm_num [hq]) (by linarith)
    interval_cases k <;> norm_num [selectDot,transverse,he]
  rw [he,M_even ho hq 1 0 (by decide),
    M_even ho hq 2 0 (by decide),
    M_even ho hq 3 0 (by decide)]
  norm_num [mixedConst,radialCoeff]

theorem cut6_1 (hw : w ∈ Standard.Λ) (hq : q w = 6) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 1 w z * (transverse w v z)^1) =
      0 := by
  have he : mean4 (fun z => selectDot 1 w z * (transverse w v z)^1) =
      (-36/24) * M w v (2*0+1) (2*0+1) +
      (13/24) * M w v (2*1+1) (2*0+1) +
      (-1/24) * M w v (2*2+1) (2*0+1) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    obtain ⟨k,he,hl,hu⟩ := short_range (r := 3) hz hw (by norm_num [hq]) (by linarith)
    interval_cases k <;> norm_num [selectDot,transverse,he] <;> ring
  rw [he,M_odd ho 0 0 (by decide),
    M_odd ho 1 0 (by decide),
    M_odd ho 2 0 (by decide)]
  norm_num [mixedConst,radialCoeff]

theorem cut6_2 (hw : w ∈ Standard.Λ) (hq : q w = 6) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 1 w z * (transverse w v z)^2) =
      (97200/196560)/6*q v := by
  have he : mean4 (fun z => selectDot 1 w z * (transverse w v z)^2) =
      (36/24) * M w v (2*1) (2*1) +
      (-13/24) * M w v (2*2) (2*1) +
      (1/24) * M w v (2*3) (2*1) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    obtain ⟨k,he,hl,hu⟩ := short_range (r := 3) hz hw (by norm_num [hq]) (by linarith)
    interval_cases k <;> norm_num [selectDot,transverse,he] <;> ring
  rw [he,M_even ho hq 1 1 (by decide),
    M_even ho hq 2 1 (by decide),
    M_even ho hq 3 1 (by decide)]
  norm_num [mixedConst,radialCoeff]
  ring

theorem cut6_3 (hw : w ∈ Standard.Λ) (hq : q w = 6) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 1 w z * (transverse w v z)^3) =
      0 := by
  have he : mean4 (fun z => selectDot 1 w z * (transverse w v z)^3) =
      (-36/24) * M w v (2*0+1) (2*1+1) +
      (13/24) * M w v (2*1+1) (2*1+1) +
      (-1/24) * M w v (2*2+1) (2*1+1) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    obtain ⟨k,he,hl,hu⟩ := short_range (r := 3) hz hw (by norm_num [hq]) (by linarith)
    interval_cases k <;> norm_num [selectDot,transverse,he] <;> ring
  rw [he,M_odd ho 0 1 (by decide),
    M_odd ho 1 1 (by decide),
    M_odd ho 2 1 (by decide)]
  norm_num [mixedConst,radialCoeff]

theorem cut6_4 (hw : w ∈ Standard.Λ) (hq : q w = 6) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 1 w z * (transverse w v z)^4) =
      (97200/196560)/6*(23/50)*q v^2 := by
  have he : mean4 (fun z => selectDot 1 w z * (transverse w v z)^4) =
      (36/24) * M w v (2*1) (2*2) +
      (-13/24) * M w v (2*2) (2*2) +
      (1/24) * M w v (2*3) (2*2) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    obtain ⟨k,he,hl,hu⟩ := short_range (r := 3) hz hw (by norm_num [hq]) (by linarith)
    interval_cases k <;> norm_num [selectDot,transverse,he] <;> ring
  rw [he,M_even ho hq 1 2 (by decide),
    M_even ho hq 2 2 (by decide),
    M_even ho hq 3 2 (by decide)]
  norm_num [mixedConst,radialCoeff]
  ring

theorem cut6_5 (hw : w ∈ Standard.Λ) (hq : q w = 6) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 1 w z * (transverse w v z)^5) =
      0 := by
  have he : mean4 (fun z => selectDot 1 w z * (transverse w v z)^5) =
      (-36/24) * M w v (2*0+1) (2*2+1) +
      (13/24) * M w v (2*1+1) (2*2+1) +
      (-1/24) * M w v (2*2+1) (2*2+1) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    obtain ⟨k,he,hl,hu⟩ := short_range (r := 3) hz hw (by norm_num [hq]) (by linarith)
    interval_cases k <;> norm_num [selectDot,transverse,he] <;> ring
  rw [he,M_odd ho 0 2 (by decide),
    M_odd ho 1 2 (by decide),
    M_odd ho 2 2 (by decide)]
  norm_num [mixedConst,radialCoeff]

end
end Leech24.Rigidity
