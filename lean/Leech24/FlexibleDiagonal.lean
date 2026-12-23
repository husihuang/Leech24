import Leech24.RelaxedRank

/-!
# Weighted diagonals for the enlarged interval
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame

structure Diagonal (t : Ax → ℝ) (s : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1/100
  first : t 0 = -s
  lower : ∀ i, i ≠ 0 → s ≤ t i
  upper : ∀ i, t i ≤ 0.210014


variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

namespace Diagonal

theorem den (a : Diagonal t s) (i : Ax) : 0 < 1+2*t i := by
  by_cases hi : i = 0
  · rw [hi,a.first]; linarith [a.small]
  linarith [a.lower i hi,a.pos]

theorem c_pos (a : Diagonal t s) (i : Ax) : 0 < c t i := inv_pos.mpr (a.den i)

theorem split (a : Diagonal t s) (i : Ax) : c t i + 2*(t i*c t i) = 1 := by
  have h := (a.den i).ne'
  unfold c
  field_simp

theorem X_eq (a : Diagonal t s) : X₀ t = 24 - 2*Y₀ t := by
  rw [eq_sub_iff_add_eq,X₀,Y₀,Finset.mul_sum,← Finset.sum_add_distrib]
  simp [a.split,Ax]

theorem X_nonneg (a : Diagonal t s) : 0 ≤ X₀ t :=
  Finset.sum_nonneg fun i _ => (a.c_pos i).le

theorem Z_nonneg (a : Diagonal t s) : 0 ≤ Z₀ t :=
  Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (a.c_pos i).le

theorem Z_le (a : Diagonal t s) : Z₀ t ≤ 2*Y₀ t := by
  let g (i : Ax) := 2*(t i*c t i) - t i^2*c t i
  have hl (i : Ax) (hi : i ≠ 0) : s ≤ g i := by
    apply (a.lower i hi).trans
    have hm : 0 ≤ t i := a.pos.le.trans (a.lower i hi)
    have hv := a.den i
    unfold g c
    field_simp
    nlinarith only [hm,a.upper i]
  have ha : -3*s ≤ g 0 := by
    unfold g c
    rw [a.first]
    have hd : 0 < 1+2*(-s) := by linarith [a.small]
    apply le_of_mul_le_mul_right _ hd
    have hh := inv_mul_cancel₀ hd.ne'
    linarith only [congrArg (fun x : ℝ => (2*(-s)-(-s)^2)*x) hh,
      mul_nonneg a.pos.le (sub_nonneg.mpr a.small),a.pos]
  have hb : (∑ _i : Fin 23, s) ≤ ∑ i : Fin 23, g i.succ :=
    Finset.sum_le_sum fun i _ => hl _ (Fin.succ_ne_zero i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hb
  rw [← sub_nonneg,Y₀,Z₀,Finset.mul_sum,← Finset.sum_sub_distrib]
  change 0 ≤ ∑ i : Fin 24, g i
  rw [Fin.sum_univ_succ]
  linarith only [a.pos,ha,hb]

theorem Y_nonneg (a : Diagonal t s) : 0 ≤ Y₀ t := by
  linarith only [a.Z_le,a.Z_nonneg]

end Diagonal

theorem Diagonal.tangent (a : Diagonal t s) (i : Ax) :
    (t i*c t i)/20 - 1/1600 ≤ t i^2*c t i := by
  have hc := a.c_pos i
  rcases le_total (t i) 0 with h | h
  · linarith only [mul_nonpos_of_nonpos_of_nonneg h hc.le,
      mul_nonneg (sq_nonneg (t i)) hc.le]
  linarith only [a.split i,mul_nonneg h hc.le,
    mul_nonneg (sq_nonneg (t i - 1/40)) hc.le]

theorem Diagonal.Z_lower (a : Diagonal t s) (m : Ax) :
    (t m)^2/(1+2*t m) + (Y₀ t - t m/(1+2*t m))/20 - 23/1600 ≤ Z₀ t := by
  let S := Finset.univ.erase m
  have hS : S.card = 23 := by
    rw [show S = Finset.univ.erase m by rfl, Finset.card_erase_of_mem (Finset.mem_univ m)]
    simp [Ax]
  have hi := Finset.sum_le_sum (s := S) fun i _ => a.tangent i
  rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,hS,nsmul_eq_mul] at hi
  unfold S at hi
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ m),Finset.sum_erase_eq_sub (Finset.mem_univ m)] at hi
  change ((Y₀ t - t m * c t m)/20 - ↑(23:ℕ)*(1/1600)) ≤ Z₀ t - t m^2 * c t m at hi
  rw [div_eq_mul_inv (t m^2),div_eq_mul_inv (t m)]
  unfold c at hi
  push_cast at hi
  linarith only [hi]

theorem Diagonal.width (a : Diagonal t s) (i : Ax) : 0 ≤ t i+s := by
  by_cases he : i = 0
  · rw [he,a.first]; linarith
  linarith [a.lower i he,a.pos]

end
end Leech24.Extraction.Flexible
