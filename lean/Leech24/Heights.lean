import Leech24.TraceRank
import Leech24.LocalGeometry

/-!
# Heights of a family of nearest points

All statements in this file retain the actual squared distance R.
This matters for the equality case of the dual-minimum argument.
-/
namespace Leech24
noncomputable section
open scoped Classical RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p x z : V} {R : ℝ}

theorem nearest_inner (hm : MinSq (L : Set V) 4)
    (hx : x ∈ L) (hz : z ∈ L) (hne : x ≠ z)
    (hu : q (x-p) ≤ 2) (hv : q (z-p) ≤ 2) : ⟪x-p, z-p⟫ ≤ 0 := by
  have ht := hm.pair hx hz hne
  have he := q_sub (x-p) (z-p)
  rw [sub_sub_sub_cancel_right] at he
  linarith

/-- An obtuse family in the closed ball of squared radius R. -/
theorem obtuse_sum {I : Type*} (s : Finset I) (v : I → V) (b : I → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i)
    (hq : ∀ i ∈ s, q (v i) ≤ R)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ ≤ 0) :
    q (∑ i ∈ s, b i • v i) ≤ R * ∑ i ∈ s, (b i)^2 := by
  rw [q_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : ∑ j ∈ s, (if j = i then R * b i ^ 2 else 0) = R * b i ^ 2 := by simp [hi]
  rw [← hi']
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases he : j = i
  · subst j
    rw [if_pos rfl, real_inner_self_eq_norm_sq, ← sq, mul_comm R]
    exact mul_le_mul_of_nonneg_left (hq i hi) (sq_nonneg _)
  · rw [if_neg he]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hb i hi) (hb j hj))
      (ho i hi j hj (Ne.symm he))

theorem heights_one_side (hm : MinSq (L : Set V) 4) (hr0 : 0 ≤ R) (hr : R ≤ 2)
    (s : Finset V) (p y : V) (hs : ∀ x ∈ s, x ∈ L ∧ q (x-p) ≤ R)
    (hp : ∀ x ∈ s, 0 ≤ ⟪y, x-p⟫) :
    ∑ x ∈ s, ⟪y, x-p⟫ ^ 2 ≤ q y * R := by
  let a := ∑ x ∈ s, ⟪y, x-p⟫ ^ 2
  let u := ∑ x ∈ s, ⟪y, x-p⟫ • (x-p)
  have hu : ⟪y, u⟫ = a := by simp only [u, a, inner_sum, real_inner_smul_right, sq]
  have hq : q u ≤ R * a := by
    refine obtuse_sum s (fun x => x-p) (fun x => ⟪y, x-p⟫) hp (fun x hx => (hs x hx).2) ?_
    intro x hx z hz hne
    exact nearest_inner hm (hs _ hx).1 (hs _ hz).1 hne
      ((hs _ hx).2.trans hr) ((hs _ hz).2.trans hr)
  have hmain := (inner_sq_le y u).trans (mul_le_mul_of_nonneg_left hq (q_nonneg _))
  rw [hu, sq, ← mul_assoc] at hmain
  by_contra! h
  have hp' : 0 < a := lt_of_le_of_lt (mul_nonneg (q_nonneg y) hr0) h
  exact (not_lt.mpr hmain) (mul_lt_mul_of_pos_right h hp')

theorem heights_two_sides (hm : MinSq (L : Set V) 4) (hr0 : 0 ≤ R) (hr : R ≤ 2)
    (s : Finset V) (p y : V) (hs : ∀ x ∈ s, x ∈ L ∧ q (x-p) ≤ R) :
    ∑ x ∈ s, ⟪y, x-p⟫ ^ 2 ≤ 2 * q y * R := by
  let P (x : V) := 0 ≤ ⟪y, x-p⟫
  have h₁ := heights_one_side hm hr0 hr (s.filter P) p y
    (fun x hx => hs x (Finset.mem_filter.mp hx).1) (fun _ hx => (Finset.mem_filter.mp hx).2)
  have h₂ := heights_one_side hm hr0 hr (s.filter fun x => ¬ P x) p (-y)
    (fun x hx => hs x (Finset.mem_filter.mp hx).1) (fun x hx => by
      rw [inner_neg_left]
      exact neg_nonneg.mpr (le_of_not_ge (Finset.mem_filter.mp hx).2))
  simp only [inner_neg_left, neg_sq, q_neg] at h₂
  rw [← Finset.sum_filter_add_sum_filter_not s P]
  linarith

end
end Leech24
