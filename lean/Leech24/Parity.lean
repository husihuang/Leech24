import Leech24.Lines
import Mathlib.Data.Set.Card

/-!
# The threshold dichotomy, Section 1.1

For each nonzero class either a single pair contributes, or all the
active points form a cross-polytope in the full ambient dimension.
We prove the sum of weights over the entire class, including the zero
class (whose intended contribution is zero).
-/
namespace Leech24
noncomputable section
open Module
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] {L : Submodule ℤ V} {v u w : V}

def shell8 (L : Submodule ℤ V) (v : V) := {w ∈ paritySet L v | q w ≤ 8}

theorem shell8_neg (hw : w ∈ shell8 L v) : -w ∈ shell8 L v :=
  ⟨⟨L.neg_mem hw.1.1, hw.1.2.neg hw.1.1⟩, by rw [q_neg]; exact hw.2⟩

theorem class_finite [ProperSpace V] [DiscreteTopology L] (v : V) :
    FiniteBalls (paritySet L v) :=
  (finite_balls L).subset (fun _ h => h.1)

variable [InnerProductSpace ℝ V]

theorem zero_class_bound (hm : MinSq (L : Set V) 4)
    (hc : SameClass L w 0) (hn : w ≠ 0) : 16 ≤ q w := by
  obtain ⟨z, hz, h⟩ := hc
  rw [sub_zero] at h
  have hne : z ≠ 0 := by
    intro he
    exact hn (by rw [h, he, add_zero])
  rw [h, q_double]
  linarith [hm z hz hne]

theorem short_shell (hm : MinSq (L : Set V) 4)
    (hw : w ∈ paritySet L v) (hs : q w < 8) :
    shell8 L v = pair w ∧
    ∀ u ∈ paritySet L v, u ∉ pair w → 16 - q w ≤ q u := by
  constructor
  · ext x
    constructor
    · intro h
      have a := short_unique hm h.1.1 (hw.2.symm.trans h.1.2) hs h.2
      rcases a with he | he
      · exact Or.inl he.symm
      · exact Or.inr (show x = -w by rw [he, neg_neg])
    · rintro (h | h)
      · rw [h]
        exact ⟨hw, hs.le⟩
      · have hx : x = -w := h
        rw [hx]
        exact shell8_neg ⟨hw, hs.le⟩
  · intro x hx h
    have hs' : x ≠ w ∧ x ≠ -w := not_or.mp (by simpa [pair] using h)
    linarith [parity_bound hm hw.1 (hx.2.symm.trans hw.2) hs'.1 hs'.2]

omit [InnerProductSpace ℝ V] in
theorem long_all (hl : ∀ w ∈ paritySet L v, 8 ≤ q w) :
    shell8 L v = {w ∈ paritySet L v | q w = 8} := by
  ext w
  exact ⟨fun h => ⟨h.1, le_antisymm h.2 (hl w h.1)⟩, fun h => ⟨h.1, h.2.le⟩⟩

theorem long_perpendicular (hm : MinSq (L : Set V) 4)
    (hl : ∀ w ∈ paritySet L v, 8 ≤ q w) :
    ∀ x ∈ shell8 L v, ∀ y ∈ shell8 L v, x ≠ y → x ≠ -y → ⟪x, y⟫ = 0 := by
  rw [long_all hl]
  exact fun _ hx _ hy he ho =>
    threshold_orthogonal hm hy.1.1 (hx.1.2.symm.trans hy.1.2) he ho hx.2 hy.2

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem long_span (hc : CoversSq (L : Set V) 2) (hv : v ∈ L)
    (hl : ∀ w ∈ paritySet L v, 8 ≤ q w) :
    Submodule.span ℝ (shell8 L v) = ⊤ := by
  rw [long_all hl]
  exact active_span (class_finite _) (by convert parity_covers hc hv using 1; norm_num) hl

theorem long_counts (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hv : v ∈ L) (hl : ∀ w ∈ paritySet L v, 8 ≤ q w) :
    Nat.card (↥(lines (shell8 L v))) = finrank ℝ V ∧
      Nat.card (↥(shell8 L v)) = finrank ℝ V * 2 := by
  have hn : ∀ w ∈ shell8 L v, w ≠ 0 := by
    intro w hw he
    have h := hl w hw.1
    rw [he, q_zero] at h
    norm_num at h
  have hfin : (shell8 L v).Finite := class_finite v 8
  have ha := orthogonal_lines_card hfin hn (long_span hc hv hl) (long_perpendicular hm hl)
  refine ⟨ha, ?_⟩
  rw [signed_card (fun _ h => shell8_neg h) (fun _ h => ne_neg (hn _ h)), ha]

/-- Lemma 1.1, with explicit antipodal pairs and the gap on other pairs. -/
theorem parity_dichotomy (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hv : v ∈ L) (hn : ¬ SameClass L v 0) :
    (∃ w ∈ paritySet L v, w ≠ 0 ∧ q w < 8 ∧ shell8 L v = pair w ∧
      ∀ u ∈ paritySet L v, u ∉ pair w → 16 - q w ≤ q u) ∨
    ((∀ w ∈ paritySet L v, 8 ≤ q w) ∧
      (∀ w ∈ shell8 L v, q w = 8) ∧ Nat.card (↥(lines (shell8 L v))) = finrank ℝ V ∧
      Nat.card (↥(shell8 L v)) = finrank ℝ V * 2 ∧
      ∀ x ∈ shell8 L v, ∀ y ∈ shell8 L v, x ≠ y → x ≠ -y → ⟪x, y⟫ = 0) := by
  by_cases hs : ∃ w ∈ paritySet L v, q w < 8
  · obtain ⟨w, hw, hs⟩ := hs
    exact Or.inl ⟨w, hw, fun he => hn (he ▸ hw.2), hs, short_shell hm hw hs⟩
  · push_neg at hs
    have ht := long_counts hm hc hv hs
    exact Or.inr ⟨hs, fun _ hw => le_antisymm hw.2 (hs _ hw.1), ht.1, ht.2,
      long_perpendicular hm hs⟩

/-- Remove the origin even in the zero parity class. -/
def weight (s : ℝ) : ℝ := if s = 0 then 0 else if s < 8 then 1 else if s = 8 then 1/24 else 0

omit [FiniteDimensional ℝ V] [DiscreteTopology L] [InnerProductSpace ℝ V] in
theorem shell_sum (hfin : (shell8 L v).Finite) {b : ℝ}
    (hw : ∀ u ∈ shell8 L v, weight (q u) = b) :
    HasSum (fun u : paritySet L v => weight (q u.val)) (Nat.card (↥(shell8 L v)) * b) := by
  classical
  letI := hfin.fintype
  let g : shell8 L v → paritySet L v := fun u => ⟨u.val, u.property.1⟩
  have hinj : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun a : paritySet L v => a.val) h)
  rw [← hinj.hasSum_iff]
  · have hh := hasSum_fintype (fun _ : shell8 L v => b)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hh
    exact hh.congr_fun fun u => hw _ u.property
  · intro u h
    have hq : 8 < q u.val := by
      by_contra! hle
      exact h ⟨⟨u.val, u.property, hle⟩, rfl⟩
    simp [weight, not_lt.mpr hq.le, hq.ne']

theorem class_sum (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hv : v ∈ L) (hn : ¬ SameClass L v 0) :
    HasSum (fun u : paritySet L v => weight (q u.val)) 2 := by
  have hfin : (shell8 L v).Finite := class_finite v 8
  rcases parity_dichotomy hm hc hv hn with ⟨w, hw, hne, hs, he, _⟩ | ⟨_, hex, _, hnum, _⟩
  · have hwt : ∀ u ∈ shell8 L v, weight (q u) = 1 := by
      rw [he]
      intro u hu
      have hh : q u = q w := by
        simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl <;> simp
      simp [weight, hh, hs, hne]
    have hnum : Nat.card (↥(shell8 L v)) = 2 := by
      rw [he]
      exact Set.ncard_pair (ne_neg hne)
    simpa [hnum] using shell_sum hfin hwt
  · have hwt : ∀ u ∈ shell8 L v, weight (q u) = 1/24 := by
      intro u hu
      rw [hex u hu]
      norm_num [weight]
    have ht := shell_sum hfin hwt
    rw [hnum, hd] at ht
    norm_num at ht
    exact ht

omit [FiniteDimensional ℝ V] [DiscreteTopology L] in
theorem zero_class_weight (hm : MinSq (L : Set V) 4) (h : SameClass L w 0) :
    weight (q w) = 0 := by
  by_cases hw : w = 0
  · simp [hw, weight]
  · have hq : 8 < q w := by linarith [zero_class_bound hm h hw]
    simp [weight, not_lt.mpr hq.le, hq.ne']

end
end Leech24
