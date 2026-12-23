import Leech24.AngleWeight

/-!
# Charging marked edges to parity classes without choosing a preferred diameter
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Submodule ℤ E} {u v w : E}

variable {I : Type*}

structure Marks (L : Submodule ℤ E) (s : Finset I) where
  vector : I → E
  mass : I → ℝ
  mem : ∀ i ∈ s, vector i ∈ L
  lower : ∀ i ∈ s, 4 ≤ q (vector i)
  upper : ∀ i ∈ s, q (vector i) ≤ 8
  nonneg : ∀ i ∈ s, 0 ≤ mass i
  around : ∀ u, (∑ i ∈ s, if vector i = u then mass i else 0) ≤ 1
  compatible : ∀ i ∈ s, ∀ j ∈ s, ∀ z ∈ L,
    (1/2:ℝ) • vector i = z + (1/2:ℝ) • vector j →
    (z = 0 ∧ vector i = z + vector j) ∨ (z = vector i ∧ z + vector j = 0)

namespace Marks

variable {s : Finset I} (M : Marks L s)

theorem line_eq {i j : I} (hi : i ∈ s) (hj : j ∈ s)
    (h : SameClass L (M.vector i) (M.vector j)) :
    M.vector i = M.vector j ∨ M.vector i = -M.vector j := by
  obtain ⟨z,hz,he⟩ := h
  have hv : (1/2:ℝ) • M.vector i = z + (1/2:ℝ) • M.vector j := by
    rw [← sub_eq_iff_eq_add,← smul_sub,he,← two_smul ℝ,smul_smul]
    norm_num
  rcases M.compatible i hi j hj z hz hv with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact Or.inl (by simpa using h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem class_bound (u : E) :
    (∑ i ∈ s, if SameClass L (M.vector i) u then M.mass i else 0) ≤ 2 := by
  by_cases h : ∃ i ∈ s, SameClass L (M.vector i) u
  · obtain ⟨i,hi,hc⟩ := h
    have he j (hj : j ∈ s) : (if SameClass L (M.vector j) u then M.mass j else 0) ≤
        (if M.vector j = M.vector i then M.mass j else 0) +
        (if M.vector j = -M.vector i then M.mass j else 0) := by
      have hn := M.nonneg j hj
      split
      next hs =>
        rcases M.line_eq hj hi (hs.trans hc.symm) with h'|h'
        · rw [if_pos h']; split <;> linarith
        · rw [if_pos h']; split <;> linarith
      next => split_ifs <;> linarith
    have hx := Finset.sum_le_sum he
    rw [Finset.sum_add_distrib] at hx
    linarith [M.around (M.vector i),M.around (-M.vector i)]
  · push_neg at h
    rw [Finset.sum_eq_zero (fun i hi => if_neg (h i hi))]
    norm_num

def charge (i : I) (x : L) :=
  M.mass i / 2 * (if SameClass L (M.vector i) x.val then radialWeight (q x.val) else 0)

theorem at_vector (x : L) : (∑ i ∈ s, M.charge i x) ≤ radialWeight (q x.val) := by
  have he i : M.charge i x =
      (if SameClass L (M.vector i) x.val then M.mass i else 0)*(radialWeight (q x.val)/2) := by
    unfold charge
    split <;> ring
  simp only [he,← Finset.sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (M.class_bound x.val)
    (div_nonneg (radial_nonneg _) (by norm_num : (0:ℝ) ≤ 2)))
  exact le_of_eq (by ring)

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem total (hd : finrank ℝ E = 24) (hm : MinSq (L : Set E) 4) (hc : CoversSq (L : Set E) 2) :
    (∑ i ∈ s, M.mass i * edgeCost (q (M.vector i))) ≤
      ∑' x : L, radialWeight (q x.val) := by
  have he i (hi : i ∈ s) : HasSum (M.charge i) (M.mass i * edgeCost (q (M.vector i))) := by
    have hh := (class_cost hd hm hc (M.mem i hi) (M.lower i hi) (M.upper i hi)).mul_left
      (M.mass i / 2)
    rw [show M.mass i / 2 * (2*edgeCost (q (M.vector i))) =
        M.mass i * edgeCost (q (M.vector i)) by ring] at hh
    exact hh
  exact hasSum_le M.at_vector (hasSum_sum he) (radial_summable L).hasSum

end Marks

end
end Leech24.Angle
