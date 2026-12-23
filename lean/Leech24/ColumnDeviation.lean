import Leech24.FlexibleMoments
import Leech24.HeightWeights

/-!
# An independent weighted-column proof of (G5)
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

open Finset

theorem column_square (v : Fin 23 → Space) (t : Fin 23 → ℝ)
    (hl : ∀ i, s ≤ t i) (hs : s ≤ 1/100) (hp : q p ≤ room s)
    (hn : ∀ i, q (v i) = 1+t i)
    (he : ∀ i, 2*⟪p,v i⟫ = t i+s)
    (h : ∀ i j, i ≠ j → 2*|⟪v i,v j⟫| ≤ t i+t j) :
    (∑ i, (t i-s)^2) ≤ (4*s+8/2000000)/(1-46/2000000) ∧
    (4*s+8/2000000)/(1-46/2000000) ≤ 4*s+11/2000000 := by
  let b (i : Fin 23) := t i-s
  let A := ∑ i, b i
  let B := ∑ i, b i^2
  let x := ∑ i, b i • v i
  have hm : q x ≤ B + (B+s*A)*A := by
    have hh := Relaxed.weighted_sum (R := 1) (c := 0) univ v b t
      (fun i _ => sub_nonneg.mpr (hl i)) (by
        intro i _ j _
        by_cases hi : i=j
        · subst j
          rw [if_pos rfl,real_inner_self_eq_norm_sq,← q,hn]
          linarith
        rw [if_neg (Ne.symm hi)]
        linarith only [h i j hi,le_abs_self ⟪v i,v j⟫])
    have hb : ∑ i, b i*t i = B+s*A := by
      unfold B A
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by unfold b; ring)
    rw [hb] at hh
    simpa only [one_mul,zero_mul,add_zero] using hh
  have hi : 2*⟪x,p⟫ = B+2*s*A := by
    rw [real_inner_comm]
    unfold x B A
    rw [inner_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right,mul_left_comm,he]
    unfold b; ring
  have hx := q_nonneg (x - (2+A) • p)
  rw [q_sub,q_smul,real_inner_smul_right] at hx
  unfold room at hp
  have hv : B ≤ 4*s + (2+A)^2/2000000 := by
    linarith only [hx,hm,congrArg (fun y : ℝ => (2+A)*y) hi,
      mul_le_mul_of_nonneg_left hp (sq_nonneg (2+A))]
  have hb : A^2 ≤ 23*B := by
    simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
      sq_sum_le_card_mul_sum_sq (s := univ) (f := b)
  constructor
  · change B ≤ _
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hv,hb,sq_nonneg (A-2)]
  rw [div_le_iff₀ (by norm_num)]
  linarith only [hs]

theorem Prepared.eq_G5 (a : Prepared f t s) :
    (∑ i, (tail t i-s)^2) ≤ (4*s+8/2000000)/(1-46/2000000) ∧
    (4*s+8/2000000)/(1-46/2000000) ≤ 4*s+11/2000000 := by
  obtain ⟨p,hp,he⟩ := a.signs (fun _ => 1) (by simp)
  simp only [one_mul] at he
  exact column_square (fun i => f i.succ) (tail t) a.tail_lower a.small hp
    (fun i => a.norm _) (fun i => he _) (fun i j h => a.pair _ _ (Fin.succ_injective _ |>.ne h))

end
end Leech24.Extraction.Flexible
