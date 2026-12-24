import Leech24.ExtraColumn
import Leech24.HeightWeights

/-!
# The estimate (13) before excluding any extra line
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset
variable {s r X Y Z Z' z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem active_equation13 (v : Fin 23 → Space) (t : Fin 23 → ℝ)
    (hl : ∀ i, s ≤ t i) (hp : q p ≤ s)
    (hn : ∀ i, q (v i) = 1+t i)
    (he : ∀ i, 2*⟪p,v i⟫ = t i+s)
    (h : ∀ i j, i ≠ j → 2*|⟪v i,v j⟫| ≤ t i+t j) :
    (∑ i, (t i-s)^2) ≤ 4*s := by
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
  change B ≤ 4*s
  linarith only [hx,hm,congrArg (fun y : ℝ => (2+A)*y) hi,
    mul_le_mul_of_nonneg_left hp (sq_nonneg (2+A))]

theorem Columns.active_square (a : Columns f t s)
    (hp : q p ≤ s) (he : ∀ i, 2*⟪p,f i⟫ = t i+s) :
    (∑ i : Fin 23, (t i.succ-s)^2) ≤ 4*s :=
  active_equation13 (fun i => f i.succ) (fun i => t i.succ)
    (fun i => a.lower _ (Fin.succ_ne_zero i)) hp
    (fun i => a.norm i.succ) (fun i => he i.succ)
    (fun i j h => a.pair i.succ j.succ ((Fin.succ_injective 23).ne h))

theorem Columns.Y_small (a : Columns f t s)
    (hp : q p ≤ s) (he : ∀ i, 2*⟪p,f i⟫ = t i+s) :
    0 < Y₀ t ∧ Y₀ t < 2 := by
  have hz : 0 < Z₀ t := by
    apply sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (a.c_pos i).le)
    refine ⟨0,mem_univ _,mul_pos ?_ (a.c_pos 0)⟩
    rw [a.first,neg_sq]
    exact sq_pos_of_pos a.pos
  have hi := a.active_square hp he
  have hh : (∑ i : Fin 23, (t i.succ-s))^2 ≤ 23*(∑ i : Fin 23, (t i.succ-s)^2) := by
    simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
      sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin 23 => t i.succ-s)
  have ht : ∑ i : Fin 23, (t i.succ-s) ≤ 1 := by
    nlinarith only [hh,hi,a.small,sq_nonneg ((∑ i : Fin 23, (t i.succ-s))-1)]
  have hc (i : Fin 23) : t i.succ*c t i.succ ≤ t i.succ := by
    have hl := a.pos.le.trans (a.lower i.succ (Fin.succ_ne_zero i))
    have hb := mul_nonneg hl (a.c_pos i.succ).le
    exact mul_le_of_le_one_right hl (by linarith only [hb,a.split i.succ])
  have hu := sum_le_sum (s := univ) (fun i _ => hc i)
  have h0 : t 0*c t 0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by rw [a.first];exact neg_nonpos.mpr a.pos.le) (a.c_pos 0).le
  refine ⟨by linarith only [a.Z_le,hz],?_⟩
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  rw [Y₀,Fin.sum_univ_succ]
  linarith only [ht,h0,hu,a.small]

end
end Leech24.Extraction
