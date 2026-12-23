import Leech24.TargetCounts
import Leech24.ShellCert7All
import Leech24.ShellCert9All
import Leech24.ShellCert25All

/-!
# The complete shell counts in Tables D2 and F3
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

theorem table_D2 : rowOf hole7 = counts7 ∧ rowOf hole9 = counts9 ∧ rowOf hole25 = counts25 :=
  table_of_counts N7.check_0_4096 N9.check_0_4096 N25.check_0_4096

theorem table_F3 :
    {x | Level hole7.hole x 2}.ncard = 196 ∧
    {x | Level hole9.hole x 2}.ncard = 81 ∧
    {x | Level hole25.hole x 2}.ncard = 5 ∧
    {x | Level hole25.hole x 7}.ncard = 55 :=
  target_counts table_D2

theorem totals_F8 :
    targets (rowOf hole7) (rowOf hole9) (rowOf hole25) = 422 ∧
    comparisons (rowOf hole7) (rowOf hole9) (rowOf hole25) = 31716 ∧
    rowOf hole7 2 + rowOf hole9 2 + rowOf hole25 2 = 282 ∧ earlier (rowOf hole25) 7 = 120 :=
  totals table_D2

end
end Leech24.Counting
