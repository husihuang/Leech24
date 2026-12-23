import Leech24.CountKernel
import Leech24.MergeCounts

/-!
# Identifying all raw data of the small arithmetic checks
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

def CenterTest (n : ℕ) (C : ZVec) := ∀ i : Ax, Fast.axis n i.val = C i

theorem test7 : CenterTest 7 Data7.centerNum := by unfold CenterTest; decide +kernel
theorem test9 : CenterTest 9 Data9.centerNum := by unfold CenterTest; decide +kernel
theorem test25 : CenterTest 25 Data25.centerNum := by unfold CenterTest; decide +kernel

theorem row_ok : ∀ j : Fin 12, Fast.row j.val = packedRow j.val := by decide +kernel

theorem word_ok (t : ℕ) {m : ℕ} (hm : m ≤ 12) : Fast.word t m = generate t m := by
  induction m with
  | zero => rfl
  | succ i ih =>
    rw [Fast.word,generate,ih (by omega),show Fast.row i = packedRow i from row_ok ⟨i,hm⟩]

theorem sumN_eq (f : ℕ → ℕ) (m : ℕ) :
    Fast.sumN f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [Fast.sumN]
  | succ i ih => rw [Fast.sumN,ih,sum_range_succ]

theorem prodZ_eq (f : ℕ → ℤ) (m : ℕ) :
    Fast.prodZ f m = ∏ i ∈ range m, f i := by
  induction m with
  | zero => simp [Fast.prodZ]
  | succ i ih => rw [Fast.prodZ,ih,prod_range_succ]

theorem raw_eq (hc : CenterTest n C) (b : ℤ) (w : ℕ) (i : Ax) :
    Fast.residue n b i.val (w.testBit i.val) = raw n C b (decoded w) i := by
  rw [Fast.residue,hc i,raw,bits,decoded,digit]
  cases w.testBit i.val <;> rfl

theorem floorB_eq (hc : CenterTest n C) (b : ℤ) (w : ℕ) :
    Fast.floorB n b w = floorSq n (raw n C b (decoded w)) := by
  rw [Fast.floorB,sumN_eq,← Fin.sum_univ_eq_sum_range,floorSq]
  apply sum_congr rfl
  intro i _
  change Fast.selectNat _ _ i.val = _
  rw [Fast.selectNat,← raw_eq hc b w i]
  cases w.testBit i.val <;> rfl

end
end Leech24.Counting
