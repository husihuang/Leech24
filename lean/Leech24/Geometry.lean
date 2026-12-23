import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Euclidean packing, covering and parity classes

Vectors on a line are identified up to sign only. All radii and minima
in the predicates below are squared, as in Section 1 and Appendix G.
The ambient real inner product space can have arbitrary dimension.
-/

namespace Leech24

open scoped RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V]

def q (x : V) : ℝ := ‖x‖ ^ 2

@[simp] theorem q_zero : q (0 : V) = 0 := by simp [q]
@[simp] theorem q_neg (x : V) : q (-x) = q x := by simp [q]
theorem q_nonneg (x : V) : 0 ≤ q x := sq_nonneg _
theorem q_pos {x : V} (h : x ≠ 0) : 0 < q x := by
  exact pow_pos (norm_pos_iff.mpr h) _
@[simp] theorem q_eq_zero {x : V} : q x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hn
    exact (q_pos hn).ne' h
  · rintro rfl
    exact q_zero

variable [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem q_sub_comm (x y : V) : q (x - y) = q (y - x) := by
  rw [← q_neg, neg_sub]

theorem q_add (x y : V) : q (x + y) = q x + 2 * ⟪x, y⟫ + q y :=
  norm_add_sq_real x y

theorem q_sub (x y : V) : q (x - y) = q x - 2 * ⟪x, y⟫ + q y :=
  norm_sub_sq_real x y

theorem q_smul (a : ℝ) (x : V) : q (a • x) = a ^ 2 * q x := by
  simp [q, norm_smul, mul_pow]

theorem q_double (x : V) : q (x + x) = 4 * q x := by
  rw [← two_smul ℝ x, q_smul]
  norm_num

theorem q_parallelogram (x y : V) :
    q (x + y) + q (x - y) = 2 * (q x + q y) := by
  rw [q_add, q_sub]
  ring

/-- A lower bound on the squared distance from the origin in an additive lattice. -/
def MinSq (L : Set V) (m : ℝ) : Prop := ∀ x ∈ L, x ≠ 0 → m ≤ q x

/-- Covering by closed balls of squared radius r. -/
def CoversSq (L : Set V) (r : ℝ) : Prop := ∀ p : V, ∃ x ∈ L, q (p - x) ≤ r

/-- An even lattice, expressed in terms of its squared norms. -/
def EvenSq (L : Set V) : Prop := ∀ x ∈ L, ∃ k : ℤ, q x = 2 * (k : ℝ)

def SameClass (L : Submodule ℤ V) (v w : V) : Prop := ∃ z ∈ L, v - w = z + z

variable {L : Submodule ℤ V} {v w : V} {m r : ℝ}

omit [InnerProductSpace ℝ V] in
theorem MinSq.pair (hm : MinSq (L : Set V) m) (hv : v ∈ L) (hw : w ∈ L)
    (hne : v ≠ w) : m ≤ q (v - w) :=
  hm _ (L.sub_mem hv hw) (sub_ne_zero.mpr hne)

/-- Every vector has a representative of squared length at most four
times the covering bound. No lower bound on the minimum is needed. -/
theorem parity_representative (hc : CoversSq (L : Set V) r) (hv : v ∈ L) :
    ∃ u ∈ L, SameClass L v u ∧ q u ≤ 4 * r := by
  obtain ⟨z, hz, hd⟩ := hc ((2⁻¹ : ℝ) • v)
  refine ⟨v - (z + z), L.sub_mem hv (L.add_mem hz hz), ⟨z, hz, ?_⟩, ?_⟩
  · abel
  · have e : v - (z + z) = (2 : ℝ) • ((2⁻¹ : ℝ) • v - z) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        one_smul, two_smul]
    rw [e, q_smul]
    linarith

/-- Both the sum and difference of two distinct lines have large norm. -/
theorem parity_two_sided (hm : MinSq (L : Set V) m) (hw : w ∈ L)
    (hclass : SameClass L v w) (hne : v ≠ w) (hopp : v ≠ -w) :
    4 * m ≤ q (v - w) ∧ 4 * m ≤ q (v + w) := by
  obtain ⟨z, hz, he⟩ := hclass
  have hp : v + w = (z + w) + (z + w) := by
    calc
      v + w = v - w + (w + w) := by abel
      _ = _ := by rw [he]; abel
  have h0 : z ≠ 0 := by
    intro h
    exact hne (sub_eq_zero.mp (by rw [he, h, add_zero]))
  have h1 : z + w ≠ 0 := by
    intro h
    apply hopp
    exact eq_neg_of_add_eq_zero_left (by rw [hp, h, add_zero])
  rw [he, hp, q_double, q_double]
  exact ⟨mul_le_mul_of_nonneg_left (hm _ hz h0) (by norm_num),
    mul_le_mul_of_nonneg_left (hm _ (L.add_mem hz hw) h1) (by norm_num)⟩

theorem parity_bound (hm : MinSq (L : Set V) m) (hw : w ∈ L)
    (hclass : SameClass L v w) (hne : v ≠ w) (hopp : v ≠ -w) :
    4 * m ≤ q v + q w := by
  obtain ⟨ha, hb⟩ := parity_two_sided hm hw hclass hne hopp
  linarith [q_parallelogram v w]

theorem parity_equality (hm : MinSq (L : Set V) m) (hw : w ∈ L)
    (hclass : SameClass L v w) (hne : v ≠ w) (hopp : v ≠ -w)
    (heq : q v + q w = 4 * m) :
    ⟪v, w⟫ = 0 ∧ q (v - w) = 4 * m ∧ q (v + w) = 4 * m := by
  obtain ⟨ha, hb⟩ := parity_two_sided hm hw hclass hne hopp
  have h₁ := q_sub v w
  have h₂ := q_add v w
  exact ⟨by linarith, by linarith, by linarith⟩

theorem short_unique (hm : MinSq (L : Set V) 4) (hw : w ∈ L)
    (hclass : SameClass L v w) (hv : q v < 8) (hsmall : q w ≤ 8) :
    v = w ∨ v = -w := by
  by_cases he : v = w
  · exact .inl he
  by_cases hn : v = -w
  · exact .inr hn
  linarith [parity_bound hm hw hclass he hn]

/-- At the exact threshold the two directions are perpendicular. -/
theorem threshold_orthogonal (hm : MinSq (L : Set V) 4) (hw : w ∈ L)
    (hclass : SameClass L v w) (hne : v ≠ w) (hopp : v ≠ -w)
    (hv : q v = 8) (hs : q w = 8) : ⟪v, w⟫ = 0 :=
  (parity_equality hm hw hclass hne hopp (by linarith)).1

end
end Leech24
