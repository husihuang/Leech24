import Leech24.RelaxedCell

/-!
# Weighted height tests with an allowance for one additional lattice point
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

def Distances (L : Submodule ℤ V) (s : Finset V) (p : V) (R c : ℝ) (e : V → ℝ) :=
  ∀ x ∈ s, x ∈ L ∧ q (x-p) ≤ R+c+e x

theorem height_gram (hm : MinSq (L : Set V) 4) (h : Distances L s p R c e)
    (hr : R ≤ 2) (hx : x ∈ s) (hz : z ∈ s) :
    ⟪x-p,z-p⟫ ≤ (if z=x then R else 0) + c + (e x + e z)/2 := by
  obtain ⟨hl,ha⟩ := h x hx
  obtain ⟨hk,hb⟩ := h z hz
  by_cases he : z=x
  · subst z
    rw [if_pos rfl,real_inner_self_eq_norm_sq,← q]; linarith
  rw [if_neg he]
  have hh := hm.pair hl hk (Ne.symm he)
  rw [← sub_sub_sub_cancel_right x z p,q_sub] at hh
  linarith

theorem weighted_sum {I : Type*} (s : Finset I) (v : I → V) (b e : I → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i)
    (hg : ∀ i ∈ s, ∀ j ∈ s, ⟪v i,v j⟫ ≤ (if j=i then R else 0) + c + (e i + e j)/2) :
    q (∑ i ∈ s, b i • v i) ≤ R * (∑ i ∈ s, b i ^ 2) +
      c * (∑ i ∈ s, b i)^2 + (∑ i ∈ s, b i*e i) * ∑ i ∈ s, b i := by
  rw [q_sum]
  have ht : ∀ i ∈ s, (∑ j ∈ s, b i * b j * ⟪v i,v j⟫) ≤
      R*b i^2 + c*b i*(∑ j ∈ s, b j) + b i*e i*(∑ j ∈ s, b j)/2 +
        b i*(∑ j ∈ s, b j*e j)/2 := by
    intro i hi
    have hd : R*b i^2 = ∑ j ∈ s, if j=i then R*b i^2 else 0 := by simp [hi]
    rw [hd,mul_sum,mul_sum,mul_sum,sum_div,sum_div,← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    apply le_trans (mul_le_mul_of_nonneg_left (hg i hi j hj) (mul_nonneg (hb i hi) (hb j hj)))
    by_cases he : j=i
    · subst j; rw [if_pos rfl,if_pos rfl]; exact le_of_eq (by ring)
    rw [if_neg he,if_neg he]; exact le_of_eq (by ring)
  apply le_trans (sum_le_sum ht)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,← mul_sum,
    ← sum_div,← sum_mul,← sum_div,← sum_mul]
  exact le_of_eq (by ring)

end
end Leech24.Relaxed
