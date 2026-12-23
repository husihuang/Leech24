import Leech24.IntrusionIndex

/-!
# Separating an arbitrary prescribed point and a valid finite cutoff for bounded shifts
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

theorem arbitrary_shift (hx : H.center+x ∈ Standard.Λ) (hq : 2 < q x)
    (ht : 1-2/q x < t) (hu : t < 1) :
    q (x-t • x) < 2 ∧ ∀ y, H.center+y ∈ Standard.Λ → y ≠ x → 2 < q (y-t • x) := by
  have hp : 0 < q x := by linarith only [hq]
  have hn : 0 < t := by
    have hh := (div_lt_one hp).mpr hq
    linarith only [hh,ht]
  have he : (1-t)*q x < 2 := (lt_div_iff₀ hp).mp (by linarith only [ht])
  constructor
  · rw [q_sub,q_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,← q]
    linarith only [he,mul_nonneg (mul_nonneg hn.le (sub_nonneg.mpr hu.le)) hp.le]
  intro y hy hne
  have ha := diff_min hx hy hne
  rw [q_sub_comm,q_sub] at ha
  rw [q_sub,q_smul,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left ha hn.le,
    mul_le_mul_of_nonneg_left (distance_lower hy) (sub_nonneg.mpr hu.le),
    mul_lt_mul_of_pos_left he hn]

theorem arbitrary_target (hx : Outer H x) :
    ∃ d, q (x-d) < 2 ∧ ∀ y, H.center+y ∈ Standard.Λ → y ≠ x → 2 < q (y-d) := by
  have hq : 2 < q x := by
    by_contra! h
    obtain ⟨a,i,hi⟩ := (H.nearest_iff standard_min standard_even hx.1).mp h
    exact hx.2 a i hi
  have hp : 0 < q x := by linarith only [hq]
  obtain ⟨t,ht,hu⟩ := exists_between (sub_lt_self (1:ℝ) (div_pos (by norm_num : (0:ℝ) < 2) hp))
  exact ⟨t • x,arbitrary_shift hx.1 hq ht hu⟩

theorem cutoff {a R : ℝ} (hp : 0 < a) (hr : 0 ≤ R)
    (hl : ∀ y, a*q y ≤ q (P y)) (hd : distanceSq P d y ≤ R^2) :
    q y ≤ (R+‖d‖)^2/a := by
  have he : ‖P y-d‖ ≤ R := le_of_sq_le_sq hd hr
  have hh : ‖P y‖ ≤ R + ‖d‖ :=
    (norm_le_norm_sub_add (P y) d).trans (add_le_add_right he _)
  rw [le_div_iff₀ hp,mul_comm]
  exact (hl y).trans (pow_le_pow_left₀ (norm_nonneg _) hh 2)

end
end Leech24.Intrusion
