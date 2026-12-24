import Leech24.CutFourDesign
import Leech24.SectionQ6
import Leech24.SectionQ10

/-!
# Signed cardinalities and powers for the two positive inner products
-/
namespace Leech24.Sections
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Rigidity Finset
open scoped InnerProductSpace
variable {w u v z : Space} {j : ℝ} {k n t : ℕ}

theorem positive_eq (hj : 0 < j)
    (he : mean4 (fun z => selectDot j w z * (transverse w u z)^k) =
          mean4 (fun z => selectDot j w z * (transverse w v z)^k)) :
    moment w j u k = moment w j v k := by
  rw [positive_cut hj,positive_cut hj] at he
  have ht : 2*(-j)^k ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero k (neg_ne_zero.mpr hj.ne'))
  exact mul_left_cancel₀ ht ((div_left_inj' (by norm_num : (196560:ℝ) ≠ 0)).mp he)

theorem equal_six (hw : w ∈ Standard.Λ) (hq : q w = 6) :
    EqualPowers w 1 5 := by
  intro k hk u v hu hv he
  apply positive_eq (by norm_num)
  interval_cases k
  · rw [cut6_0 hw hq hu,cut6_0 hw hq hv]
  · rw [cut6_1 hw hq hu,cut6_1 hw hq hv]
  · rw [cut6_2 hw hq hu,cut6_2 hw hq hv,he]
  · rw [cut6_3 hw hq hu,cut6_3 hw hq hv]
  · rw [cut6_4 hw hq hu,cut6_4 hw hq hv,he]
  · rw [cut6_5 hw hq hu,cut6_5 hw hq hv]

theorem count_six (hw : w ∈ Standard.Λ) (hq : q w = 6) :
    (cut w 1).card = 48600 := by
  have hh := cut6_0 (v := 0) hw hq (by simp)
  rw [positive_cut (by norm_num),moment_zero] at hh
  exact_mod_cast (show ((cut w 1).card:ℝ) = 48600 by linarith only [hh])

theorem equal_ten (hw : w ∈ Standard.Λ) (hq : q w = 10) :
    EqualPowers w 3 1 := by
  intro k hk u v hu hv he
  apply positive_eq (by norm_num)
  interval_cases k
  · rw [cut10_0 hw hq hu,cut10_0 hw hq hv]
  · rw [cut10_1 hw hq hu,cut10_1 hw hq hv]

theorem count_ten (hw : w ∈ Standard.Λ) (hq : q w = 10) :
    (cut w 3).card = 4050 := by
  have hh := cut10_0 (v := 0) hw hq (by simp)
  rw [positive_cut (by norm_num),moment_zero] at hh
  exact_mod_cast (show ((cut w 3).card:ℝ) = 4050 by linarith only [hh])

end
end Leech24.Sections
