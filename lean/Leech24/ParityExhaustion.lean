import Leech24.ParityCapacity

/-!
# Counting all parity classes using the three small shells
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {C : BCode} {h : Golay C} {v w x y : Space} {r t : ℝ}
variable {X : Type*} [AddCommGroup X] (p : Projection (twice h.lattice) h.lattice X)

theorem slice_zero (hr : 0 < r) (hu : r ≤ 8) : slice h (p.rep 0) r = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  have he : SameClass h.lattice (p.rep 0) 0 :=
    same_zero.mpr ((p.kernel _).mp (p.project_section 0))
  obtain ⟨⟨_,hy⟩,hh⟩ := mem_slice.mp hy
  have hl := zero_class_bound (min_lattice h) (hh.symm.trans he) (fun he' => by
    rw [he',q_zero] at hy; linarith)
  linarith

def score (v : Space) (h : Golay C) :=
  24*(slice h v 4).card + 24*(slice h v 6).card + (slice h v 8).card

theorem cap_score (h : Golay C) (v : Space) : score v h ≤ 48 := by
  unfold score
  rcases (slice h v 4).eq_empty_or_nonempty with h4|⟨x,hx⟩
  · rw [h4,Finset.card_empty,mul_zero,zero_add]
    rcases (slice h v 6).eq_empty_or_nonempty with h6|⟨x,hx⟩
    · rw [h6,Finset.card_empty,mul_zero,zero_add]
      exact (eight_cap h v).1
    rw [incompatible hx (by norm_num) le_rfl (by norm_num),Finset.card_empty]
    have hh := short_cap h v (show (6:ℝ) < 8 by norm_num)
    omega
  rw [incompatible hx (by norm_num) (show (6:ℝ) ≤ 8 by norm_num) (by norm_num),
    incompatible hx (by norm_num) le_rfl (by norm_num),Finset.card_empty]
  have hh := short_cap h v (show (4:ℝ) < 8 by norm_num)
  omega

theorem score_zero : score (p.rep 0) h = 0 := by
  simp [score,slice_zero p (show (0:ℝ) < 4 by norm_num) (by norm_num),
    slice_zero p (show (0:ℝ) < 6 by norm_num) (by norm_num),
    slice_zero p (show (0:ℝ) < 8 by norm_num) (by norm_num)]

variable [Fintype X]

theorem count_slice (r : ℝ) :
    (∑ a : X, (slice h (p.rep a) r).card) = (sphere h r).card := by
  let g := fun x : Space => if hx : x ∈ h.lattice then p.π ⟨x,hx⟩ else 0
  have he (a : X) : slice h (p.rep a) r = {x ∈ sphere h r | g x = a} := by
    unfold slice
    refine Finset.filter_congr ?_
    intro x hx
    have hl := (mem_sphere.mp hx).1
    change SameClass _ _ _ ↔ (if hx : x ∈ h.lattice then p.π ⟨x,hx⟩ else 0) = _
    rw [dif_pos hl,same_iff,eq_comm]
    exact (p.same (v := p.sectionMap a) (w := ⟨x,hl⟩)).symm.trans (by rw [p.project_section])
  simp only [he]
  simpa only [Finset.mem_univ,Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter (sphere h r) Finset.univ g

theorem score_total :
    (∑ a : X, (score (p.rep a) h + if a = 0 then 48 else 0)) =
      ∑ _ : X, (48:ℕ) := by
  have hc : Fintype.card X = 2^24 := by
    rw [← Nat.card_eq_fintype_card,← p.index,twice_index]
    simp [Space,Ax]
  simp only [score,Finset.sum_add_distrib,← Finset.mul_sum,count_slice,
    first_card,six_card,eight_card,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,hc]
  norm_num

theorem score_exact (a : X) (ha : a ≠ 0) : score (p.rep a) h = 48 := by
  have hp (b : X) (_ : b ∈ Finset.univ) :
      score (p.rep b) h + (if b = 0 then 48 else 0) ≤ 48 := by
    by_cases hb : b = 0
    · simp [hb,score_zero p]
    simp [hb,cap_score]
  have he := (Finset.sum_eq_sum_iff_of_le hp).mp (score_total p) a (Finset.mem_univ _)
  simpa only [if_neg ha,add_zero] using he

end
end Leech24.Cover
