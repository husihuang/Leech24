import Leech24.SectionQ4
import Leech24.ShellSections

/-!
# Passing from symmetric selectors to the specified signed inner product
-/
namespace Leech24.Sections
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Rigidity Finset
open scoped InnerProductSpace
variable {w u v z : Space} {j : ℝ} {k n t : ℕ}

def cut (w : Space) (j : ℝ) := sectionAt star_golay w j

theorem mem_cut : z ∈ cut w j ↔ z ∈ shell4 ∧ ⟪z,w⟫ = j := mem_filter

def moment (w : Space) (j : ℝ) (v : Space) (k : ℕ) :=
  ∑ z ∈ cut w j, ⟪z,v⟫^k

theorem moment_zero (w v : Space) (j : ℝ) : moment w j v 0 = ((cut w j).card:ℝ) := by
  simp [moment]

theorem orthogonal_cut (w v : Space) (k : ℕ) :
    mean4 (fun z => selectDot 0 w z * ⟪z,v⟫^k) = moment w 0 v k / 196560 := by
  simp [mean4,moment,cut,sectionAt,shell4,selectDot,Finset.sum_filter,ite_mul]

theorem orthogonal_odd (w v : Space) (hk : Odd k) : moment w 0 v k = 0 := by
  have hh := Frame.Shell.sum_neg star_golay
    (fun z => if ⟪z,w⟫ = 0 then ⟪z,v⟫^k else 0)
  simp only [inner_neg_left,neg_eq_zero,hk.neg_pow,show ∀ (p : Prop) [Decidable p] (x : ℝ), (if p then -x else 0) = -(if p then x else 0) by intros;split <;> simp,Finset.sum_neg_distrib] at hh
  rw [moment,cut,sectionAt,sum_filter]
  linarith only [hh]

theorem positive_cut (hj : 0 < j) (w v : Space) (k : ℕ) :
    mean4 (fun z => selectDot j w z * (transverse w v z)^k) =
      2*(-j)^k * moment w j v k / 196560 := by
  let f := fun z => if ⟪z,w⟫ = j then ⟪z,v⟫^k else 0
  have hp (z : Space) : selectDot j w z * (transverse w v z)^k =
      (-j)^k * (f (-z) + f z) := by
    by_cases h : ⟪z,w⟫ = j
    · have hl : -j ≠ j := by linarith
      simp [selectDot,transverse,f,inner_neg_left,h,hl,← mul_pow]
    by_cases h' : ⟪z,w⟫ = -j
    · have hl : -j ≠ j := by linarith
      simp [selectDot,transverse,f,inner_neg_left,h',hl,← mul_pow]
    have ha : -⟪z,w⟫ ≠ j := fun e => h' (by linarith)
    simp [selectDot,transverse,f,inner_neg_left,h,h',ha]
  have he : (∑ z ∈ sphere star_golay 4, f z) = moment w j v k := by
    rw [moment,cut,sectionAt,sum_filter]
  simp only [mean4,hp,shell4,← mul_sum,sum_add_distrib,Frame.Shell.sum_neg,he]
  ring

end
end Leech24.Sections
