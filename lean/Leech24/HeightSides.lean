import Leech24.HeightWeights

/-!
# One-sided and two-sided energy inequalities for vertical sections
-/
namespace Leech24.Relaxed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Voronoi Filter Metric Finset
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p u y d w x z : V} {a : ℝ}

variable {s : Finset V} {R c B : ℝ} {e : V → ℝ}

theorem height_bound (hm : MinSq (L : Set V) 4) (hd : Distances L s p R c e)
    (hr : R ≤ 2) (hr' : 0 ≤ R) (hc : 0 ≤ c) (hb : 0 ≤ B)
    (hp : ∀ x ∈ s, 0 ≤ ⟪y,x-p⟫)
    (he : ∀ b : V → ℝ, (∑ x ∈ s, b x*e x)*(∑ x ∈ s, b x) ≤ B*(∑ x ∈ s, b x^2)) :
    ∑ x ∈ s, ⟪y,x-p⟫^2 ≤ q y*(R+s.card*c+B) := by
  let b := fun x => ⟪y,x-p⟫
  let m := ∑ x ∈ s, b x ^ 2
  let v := ∑ x ∈ s, b x • (x-p)
  have hv : ⟪y,v⟫ = m := by simp only [v,m,b,inner_sum,real_inner_smul_right,sq]
  have ht : q v ≤ (R+s.card*c+B)*m := by
    apply (weighted_sum s (fun x => x-p) b e hp
      (fun _ hx _ hz => height_gram hm hd hr hx hz)).trans
    have hh := sq_sum_le_card_mul_sum_sq (s := s) (f := b)
    unfold m
    linarith only [he b,mul_le_mul_of_nonneg_left hh hc]
  have hh := (inner_sq_le y v).trans (mul_le_mul_of_nonneg_left ht (q_nonneg _))
  rw [hv,sq,← mul_assoc] at hh
  by_contra! ha
  have hpos : 0 < m := (mul_nonneg (q_nonneg _) (by positivity)).trans_lt ha
  exact hh.not_gt (mul_lt_mul_of_pos_right ha hpos)

theorem side (hm : MinSq (L : Set V) 4)
    (hd : ∀ x ∈ s, x ∈ L ∧ q (x-p) ≤ R+c)
    (hr : R ≤ 2) (hr' : 0 ≤ R) (hc : 0 ≤ c)
    (hp : ∀ x ∈ s, 0 ≤ ⟪y,x-p⟫) :
    ∑ x ∈ s, ⟪y,x-p⟫^2 ≤ q y*(R+s.card*c) := by
  have hh : Distances L s p R c (fun _ => 0) := by simpa [Distances] using hd
  simpa only [add_zero] using height_bound hm hh hr hr' hc le_rfl hp (fun b => by simp)

theorem split_count_eq {I : Type*} (s : Finset I) (P : I → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter fun x => ¬ P x).card = s.card := by
  simpa using sum_filter_add_sum_filter_not s P (fun _ => (1:ℕ))

theorem sides (hm : MinSq (L : Set V) 4)
    (hd : ∀ x ∈ s, x ∈ L ∧ q (x-p) ≤ R+c)
    (hr : R ≤ 2) (hr' : 0 ≤ R) (hc : 0 ≤ c) (y : V) :
    ∑ x ∈ s, ⟪y,x-p⟫^2 ≤ q y*(2*R+s.card*c) := by
  let P (x : V) := 0 ≤ ⟪y,x-p⟫
  have h₁ := side (s := s.filter P) (y := y) hm (fun _ h => hd _ (mem_filter.mp h).1)
    hr hr' hc (fun _ h => (mem_filter.mp h).2)
  have h₂ := side (s := s.filter fun x => ¬ P x) (y := -y) hm
    (fun _ h => hd _ (mem_filter.mp h).1) hr hr' hc (fun x hx => by
      rw [inner_neg_left]; exact neg_nonneg.mpr (le_of_not_ge (mem_filter.mp hx).2))
  simp only [inner_neg_left,neg_sq,q_neg] at h₂
  have hh := add_le_add h₁ h₂
  rw [sum_filter_add_sum_filter_not,← mul_add,add_add_add_comm,← add_mul,
    ← Nat.cast_add,split_count_eq] at hh
  exact hh.trans_eq (by ring)

end
end Leech24.Relaxed
