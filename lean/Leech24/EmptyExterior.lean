import Leech24.BlockAverage

/-!
# Averaging all one-coordinate corrections when the exterior is empty
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {a w : Word}

theorem base_empty (he : exterior w a = ∅) :
    (4:ℝ) • basePoint w a = stripe (supp w) a := by
  rw [base_scaled,he]
  simp [mask]

theorem quarter_correction (hw : BlockWord N w) (hF : LargeImage N F)
    (ha : ModIn N (basePoint w a)) (he : exterior w a = ∅) (hn : basePoint w a ∉ N)
    (i : Ax) : 32 ≤ q (F (stripe (supp w) a - (4:ℝ) • (spin a i • basisVec i))) := by
  have hs : ∃ z, Odd (tot z) ∧ iv z = -(spin a i • basisVec i) := by
    rcases spin_cases a i with h|h
    · exact ⟨-unitZ i,by rw [map_neg,tot_unitZ,Int.odd_iff]; decide,
        by rw [map_neg,h,one_smul]; rfl⟩
    · exact ⟨unitZ i,by rw [tot_unitZ,Int.odd_iff]; decide,by rw [h,neg_one_smul,neg_neg]; rfl⟩
  obtain ⟨z,hz,hi⟩ := hs
  have hh := hF _ (ha.alternative hw.exact_grid hn hz) (base_ne hw.nonzero a z)
  rw [← base_empty he,sub_eq_add_neg,← smul_neg,← hi,← smul_add,map_smul,q_smul]
  linarith

theorem correction_sum (F : Space →ₗ[ℝ] V) (s : Finset Ax) (a : Word) :
    ∑ i ∈ s, q (F (stripe s a - (4:ℝ) • (spin a i • basisVec i))) =
      ((s.card:ℝ)-8)*q (F (stripe s a)) + 16*∑ i ∈ s, q (F (basisVec i)) := by
  let y := F (stripe s a)
  let v (i) := F (spin a i • basisVec i)
  have hn (i) : q (v i) = q (F (basisVec i)) := by
    rw [show v i = _ from map_smul F (spin a i) (basisVec i),q_smul,sq,spin_sq,one_mul]
  have hs : ∑ i ∈ s, v i = y := by unfold v; rw [← map_sum]; rfl
  have he (i) : q (F (stripe s a - (4:ℝ) • (spin a i • basisVec i))) =
      q y - 8*⟪y,v i⟫ + 16*q (F (basisVec i)) := by
    rw [map_sub,map_smul,q_sub,real_inner_smul_right,q_smul,← hn]
    change q y - 2*(4*⟪y,v i⟫) + 4^2*q (v i) = _
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← inner_sum,
    hs,Finset.sum_const,nsmul_eq_mul]
  rw [show ⟪y,y⟫ = q y from real_inner_self_eq_norm_sq _]
  unfold y
  ring

theorem corrected_deficit (hw : BlockWord N w) (hF : LargeImage N F) (hb : budget F < 0.745)
    (ha : ModIn N (basePoint w a)) (he : exterior w a = ∅) (hn : basePoint w a ∉ N) :
    ((supp w).card:ℝ)*32 ≤ ((supp w).card-8:ℝ)*q (F (stripe (supp w) a)) +
      16*((supp w).card + (0.745:ℝ)) := by
  have hh := Finset.sum_le_sum (s := supp w) (fun i _ => quarter_correction hw hF ha he hn i)
  rw [Finset.sum_const,nsmul_eq_mul,correction_sum] at hh
  linarith [sum_deviation F (supp w)]

theorem empty_table {k : ℕ} {v : ℝ} (h : k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨
    k = 16 ∨ k = 18 ∨ k = 20 ∨ k = 22) (hu : v ≤ k + maxCopies k * (0.745:ℝ)) :
    v < 32 ∧ (k-8:ℝ)*v + 16*(k+(0.745:ℝ)) < (k:ℝ)*32 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    constructor <;> norm_num [maxCopies] at hu ⊢ <;> linarith

theorem exclude_empty (hw : BlockWord N w) (hF : LargeImage N F) (hb : budget F < 0.745)
    (ha : ModIn N (basePoint w a)) (he : exterior w a = ∅) : False := by
  obtain ⟨d,hd,ht,hu⟩ := hw.small_stripe hF ha
  have hs := empty_table hw.sizes (hu.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((cost_le _ _).trans hb.le) (Nat.cast_nonneg _))))
  have he' := ht.trans he
  by_cases hn : basePoint w d ∈ N
  · have hv := hF _ hn (show basePoint w d ≠ 0 from by simpa using base_ne hw.nonzero d 0)
    have hh := hs.1
    rw [← base_empty he',map_smul,q_smul] at hh
    linarith
  exact hs.2.not_ge (corrected_deficit hw hF hb hd he' hn)

end
end Leech24.Frame
