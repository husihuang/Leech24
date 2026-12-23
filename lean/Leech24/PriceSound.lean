import Leech24.ThreeBlocks
import Leech24.HeightSigns
import Leech24.ProfileCount

import Leech24.PriceRows

/-!
# Soundness of the finite integer certificates
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

structure Distribution (S : Scheme) (B : ℕ) (X : Type) [Fintype X] [Zero X] where
  col : X → Kind
  atZero : col 0 = origin
  big : B ≤ Fintype.card X
  kind : ∀ i, i ≠ 0 → nontrivialKind S (col i)
  single : ∀ k s, admissibleRow S.p k s → amount S origin k s ≤ (layerLimit S.p s:ℤ)
  pair : ∀ k s, admissibleRow S.p k s → ∀ i, i ≠ 0 →
    amount S origin k s + amount S (col i) k s ≤ (layerLimit S.p s:ℤ)
  row : ∀ r : Rate, r.valid S.p → ∑ i, r.tariff S (col i) ≤ r.ceiling S.p

variable {S : Scheme} {B : ℕ} {X : Type} [Fintype X] [Zero X]
  (D : Distribution S B X)

theorem upTo_at {f : ℕ → Bool} {n i : ℕ} (h : upTo f n) (hi : i ≤ n) : f i := by
  induction n with
  | zero => simpa only [Nat.eq_zero_of_le_zero hi,upTo] using h
  | succ n ih =>
    rw [upTo,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hi with he|he
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

theorem checkAll_at {rs : Rates} {r h : ℕ} (ha : checkAll S rs r h)
    {x : Kind} (hx : nontrivialKind S x) : checkKind S rs r h x := by
  rcases x with ⟨⟨i,j,k⟩,b⟩
  obtain ⟨⟨hi,hj,hk⟩,hb,hu,he⟩ := hx
  simp only [checkAll] at ha
  have hd₁ := upTo_at ha hi
  have hd₂ := upTo_at hd₁ hj
  have hd := upTo_at hd₂ hk
  simp only [if_pos (And.intro hu he),Bool.and_eq_true] at hd
  change b ≤ 1 at hb
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · exact hd.1
  · exact hd.2

theorem Distribution.total (rs : Rates) (hr : validRates S.p rs) :
    ∑ i, tariff S (D.col i) rs ≤ ceilingCost S.p rs := by
  induction rs with
  | nil => simp [tariff,ceilingCost]
  | cons a rs ih =>
    rcases a with ⟨m,q⟩
    rw [validRates,Bool.and_eq_true] at hr
    simp only [tariff,ceilingCost,Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (D.row q hr.1) (by positivity)) (ih hr.2)

theorem Distribution.low {rs : Rates} {r h : ℕ} (ha : checkAll S rs r h)
    (i : X) (hi : i ≠ 0) : (r:ℤ) ≤ tariff S (D.col i) rs := by
  have ht := checkAll_at ha (D.kind i hi)
  unfold checkKind at ht
  dsimp only at ht
  split at ht
  next => exact of_decide_eq_true ht
  next =>
    simp only [forbidden,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact False.elim (not_lt.mpr (D.pair _ _ ht.1 i hi) ht.2)

include D in
theorem no_distribution (he : Excluded S B) : False := by
  cases he with
  | byZero k s test =>
    rw [zeroFail,Bool.and_eq_true,decide_eq_true_eq] at test
    exact not_lt.mpr (D.single k s test.1) test.2
  | byRows rs r h test =>
    simp only [certify,Bool.and_eq_true,decide_eq_true_eq] at test
    have hl (i : X) :
        (if i=0 then tariff S origin rs - (r:ℤ) else 0) + (r:ℤ) ≤ tariff S (D.col i) rs := by
      split
      next he => rw [he,D.atZero,sub_add_cancel]
      next hn => rw [zero_add]; exact D.low test.2 _ hn
    have ha := (Finset.sum_le_sum (fun i _ => hl i)).trans (D.total rs test.1.1)
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
    have hb := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr D.big) (Int.natCast_nonneg r)
    have hb' : (B:ℤ)*r ≤ (Fintype.card X:ℤ)*r := hb
    linarith only [ha,hb',test.1.2]

end
end Leech24.Frame
