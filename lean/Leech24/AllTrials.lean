import Leech24.TrialForm

/-!
# Integer test polynomials for all 23 proper ranks
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}

theorem rank1 : Trial 1 1 (-11) 24 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank2 : Trial 2 5 (-45) 84 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank3 : Trial 3 3 (-23) 38 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank4 : Trial 4 2 (-13) 19 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank5 : Trial 5 1 (-6) 8 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank6 : Trial 6 1 (-5) 6 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank7 : Trial 7 2 (-9) 10 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank8 : Trial 8 3 (-13) 13 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank9 : Trial 9 4 (-16) 15 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank10 : Trial 10 5 (-19) 17 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank11 : Trial 11 8 (-29) 25 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank12 : Trial 12 5 (-17) 14 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank13 : Trial 13 8 (-25) 19 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank14 : Trial 14 5 (-15) 11 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank15 : Trial 15 7 (-20) 14 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank16 : Trial 16 8 (-22) 15 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank17 : Trial 17 12 (-31) 20 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank18 : Trial 18 18 (-44) 27 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank19 : Trial 19 3 (-7) 4 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank20 : Trial 20 4 (-9) 5 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank21 : Trial 21 5 (-11) 6 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank22 : Trial 22 6 (-13) 7 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem rank23 : Trial 23 414 (-891) 478 := by
  norm_num [Trial,poly,coeff,betaM,cutoff,min_def]

theorem trials (n : ℕ) (h : 1 ≤ n) (hu : n ≤ 23) : ∃ a l c, Trial n a l c := by
  interval_cases n
  · exact ⟨_,_,_,rank1⟩
  · exact ⟨_,_,_,rank2⟩
  · exact ⟨_,_,_,rank3⟩
  · exact ⟨_,_,_,rank4⟩
  · exact ⟨_,_,_,rank5⟩
  · exact ⟨_,_,_,rank6⟩
  · exact ⟨_,_,_,rank7⟩
  · exact ⟨_,_,_,rank8⟩
  · exact ⟨_,_,_,rank9⟩
  · exact ⟨_,_,_,rank10⟩
  · exact ⟨_,_,_,rank11⟩
  · exact ⟨_,_,_,rank12⟩
  · exact ⟨_,_,_,rank13⟩
  · exact ⟨_,_,_,rank14⟩
  · exact ⟨_,_,_,rank15⟩
  · exact ⟨_,_,_,rank16⟩
  · exact ⟨_,_,_,rank17⟩
  · exact ⟨_,_,_,rank18⟩
  · exact ⟨_,_,_,rank19⟩
  · exact ⟨_,_,_,rank20⟩
  · exact ⟨_,_,_,rank21⟩
  · exact ⟨_,_,_,rank22⟩
  · exact ⟨_,_,_,rank23⟩

end
end Leech24.Rigidity
