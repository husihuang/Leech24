import Leech24.CutIndicators

/-!
# Selected moments for a vector of squared length 10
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

theorem cut10_0 (hw : w ∈ Standard.Λ) (hq : q w = 10) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 3 w z * (transverse w v z)^0) =
      8100/196560 := by
  have he : mean4 (fun z => selectDot 3 w z * (transverse w v z)^0) =
      (1600/40320) * M w v (2*1) (2*0) +
      (-2164/40320) * M w v (2*2) (2*0) +
      (609/40320) * M w v (2*3) (2*0) +
      (-46/40320) * M w v (2*4) (2*0) +
      (1/40320) * M w v (2*5) (2*0) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    obtain ⟨k,he,hl,hu⟩ := short_range (r := 5) hz hw (by norm_num [hq]) (by linarith)
    interval_cases k <;> norm_num [selectDot,transverse,he]
  rw [he,M_even ho hq 1 0 (by decide),
    M_even ho hq 2 0 (by decide),
    M_even ho hq 3 0 (by decide),
    M_even ho hq 4 0 (by decide),
    M_even ho hq 5 0 (by decide)]
  norm_num [mixedConst,radialCoeff]

theorem cut10_1 (hw : w ∈ Standard.Λ) (hq : q w = 10) (ho : ⟪v,w⟫ = 0) :
    mean4 (fun z => selectDot 3 w z * (transverse w v z)^1) =
      0 := by
  have he : mean4 (fun z => selectDot 3 w z * (transverse w v z)^1) =
      (-1600/4480) * M w v (2*0+1) (2*0+1) +
      (2164/4480) * M w v (2*1+1) (2*0+1) +
      (-609/4480) * M w v (2*2+1) (2*0+1) +
      (46/4480) * M w v (2*3+1) (2*0+1) +
      (-1/4480) * M w v (2*4+1) (2*0+1) := by
    unfold M
    rw [← mean4_mul,← mean4_mul,← mean4_mul,← mean4_mul,← mean4_mul,← mean4_add,← mean4_add,← mean4_add,← mean4_add]
    refine mean4_congr fun z hz => ?_
    obtain ⟨k,he,hl,hu⟩ := short_range (r := 5) hz hw (by norm_num [hq]) (by linarith)
    interval_cases k <;> norm_num [selectDot,transverse,he] <;> ring
  rw [he,M_odd ho 0 0 (by decide),
    M_odd ho 1 0 (by decide),
    M_odd ho 2 0 (by decide),
    M_odd ho 3 0 (by decide),
    M_odd ho 4 0 (by decide)]
  norm_num [mixedConst,radialCoeff]

end
end Leech24.Rigidity
