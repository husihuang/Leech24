import Leech24.Torus
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summability without an asymptotic hypothesis

A Gaussian in any nonsingular linear coordinates, with any fixed
translation, has a summable majorant on translates of each compact set.
The bounds work with the sup norm on the real product space.
-/
namespace Leech24.Torus
noncomputable section
variable {ι : Type} [Fintype ι]

/-- Finite-dimensional product test on a discrete box, with no
measurability conditions and no enumeration of the lattice. -/
theorem product_test (g : ℤ → ℝ) (hg : ∀ n, 0 ≤ g n) (hs : Summable g) :
    Summable (fun z : ι → ℤ => ∏ i, g (z i)) := by
  classical
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' n, g n)
    (fun z => Finset.prod_nonneg (fun _ _ => hg _)) ?_
  intro t
  let s (i : ι) := t.image (fun z => z i)
  have ht : t ⊆ Fintype.piFinset s := by
    intro z hz
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hz
  apply (Finset.sum_le_sum_of_subset_of_nonneg ht
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => hg _)).trans
  rw [← Finset.prod_univ_sum s (fun _ n => g n)]
  exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => hg _)
    fun _ _ => hs.sum_le_tsum _ (fun _ _ => hg _)

theorem exp_abs_int {a : ℝ} (ha : 0 < a) :
    Summable (fun z : ℤ => Real.exp (-a * |(z : ℝ)|)) := by
  have hs : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ))) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-a)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).congr ?_
    intro n
    rw [mul_comm, Real.exp_nat_mul]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using hs

theorem exp_product {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Grid ι => Real.exp (-a * ∑ i, |z.val i|)) := by
  rw [← gridEquiv.summable_iff]
  refine (product_test (ι := ι) _ (fun _ => (Real.exp_pos _).le) (exp_abs_int ha)).congr ?_
  intro z
  simp only [Function.comp_apply, gridEquiv_apply, castVec, Finset.mul_sum, Real.exp_sum]

def ExpDecay (f : (ι → ℝ) → ℂ) : Prop :=
  ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (-a * ‖x‖)

theorem ExpDecay.majorized {f : (ι → ℝ) → ℂ} (hf : ExpDecay f) : Majorized f := by
  obtain ⟨C, a, hp, ha, h⟩ := hf
  intro A hA
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hn' : 0 < n + 1 := by linarith
  let t := a / (n + 1)
  have ht : 0 < t := div_pos ha hn'
  refine ⟨_, (exp_product (ι := ι) ht).mul_left (C * Real.exp (a * A)), ?_⟩
  intro z x hx
  have hz : ∑ i, |z.val i| ≤ (n + 1) * ‖z.val‖ := by
    calc
      _ ≤ ∑ _i : ι, ‖z.val‖ := Finset.sum_le_sum fun i _ =>
        by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z.val i
      _ = n * ‖z.val‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by linarith [norm_nonneg z.val]
  have hz' : t * (∑ i, |z.val i|) ≤ a * (‖z.val + x‖ + A) := by
    calc
      _ ≤ t * ((n + 1) * ‖z.val‖) := mul_le_mul_of_nonneg_left hz ht.le
      _ = a * ‖z.val‖ := by rw [← mul_assoc, show t * (n + 1) = a from div_mul_cancel₀ _ hn'.ne']
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ha.le
        have hb := norm_sub_le (z.val + x) x
        rw [add_sub_cancel_right] at hb
        linarith
  apply (h _).trans
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp

theorem ExpDecay.summable {f : (ι → ℝ) → ℂ} (hf : ExpDecay f) :
    Summable fun k : ι → ℤ => f (castVec k) := by
  have ht := (hf.majorized.sum 0).summable
  simpa only [Function.comp_apply, gridEquiv_apply, add_zero] using gridEquiv.summable_iff.mpr ht

/-- The lower quadratic estimate may be in any nonsingular coordinates. -/
theorem exp_decay_linear {f : (ι → ℝ) → ℂ} (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (y : ι → ℝ) {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 < δ)
    (h : ∀ x, ‖f x‖ ≤ c * Real.exp (-δ * ‖A x - y‖ ^ 2)) : ExpDecay f := by
  let d := ‖A.symm.toContinuousLinearMap‖ + 1
  have hd' : 0 < d := by unfold d; positivity
  let a := δ / d
  have ha : 0 < a := div_pos hd hd'
  refine ⟨c * Real.exp (δ * (1 + ‖y‖)), a, by positivity, ha, ?_⟩
  intro x
  have hb : ‖x‖ ≤ d * (‖A x - y‖ ^ 2 + (1 + ‖y‖)) := by
    calc
      _ = ‖A.symm.toContinuousLinearMap (A x)‖ := by simp
      _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A x‖ := A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ d * ‖A x‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hd'.le
        have hxy := norm_add_le (A x - y) y
        rw [sub_add_cancel] at hxy
        nlinarith [sq_nonneg (‖A x - y‖ - 1 / 2)]
  have ht := mul_le_mul_of_nonneg_left hb ha.le
  rw [← mul_assoc, show a * d = δ from div_mul_cancel₀ _ hd'.ne'] at ht
  apply (h x).trans
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc

end
end Leech24.Torus
