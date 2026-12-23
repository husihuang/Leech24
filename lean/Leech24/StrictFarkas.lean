import Leech24.StrictCone

/-!
# A strict alternative with nonnegative primal variables
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)} {b : ι → ℝ}

omit [Fintype κ] in
theorem separate (h : b ∉ feasible A) :
    ∃ f : (ι → ℝ) →L[ℝ] ℝ, f b ≤ 0 ∧ 0 < f 1 ∧
      ∀ (x : ι → ℝ) (w : κ → ℝ), (∀ i, 0 ≤ w i) → (∀ i, A w i ≤ x i) → 0 ≤ f x := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open (cone_convex A) (cone_open A) h
  have hp : f b < f 1 := by simpa using hf _ (cone_ones A (by norm_num : (0:ℝ) < 1))
  have hn (x : ι → ℝ) (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, A w i ≤ x i) :
      0 ≤ f x := by
    by_contra! hx
    let t := (f 1 - f b) / (-f x)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.le) (neg_nonneg.mpr hx.le)
    have he := hf _ (cone_shift ht hw ha)
    rw [map_add,map_smul,smul_eq_mul] at he
    have hh : t*(-f x) = f 1 - f b := div_mul_cancel₀ _ (neg_ne_zero.mpr hx.ne)
    linarith only [he,hh]
  have ha : f b ≤ 0 := by
    by_contra! hx
    have h1 : 0 < f 1 := hx.trans hp
    have he := hf _ (cone_ones A (div_pos hx h1))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h1.ne'] at he
    exact (lt_irrefl _ he)
  have h1 : 0 < f 1 := by
    have hz := hn 1 0 (fun _ => le_rfl) (by simp)
    rcases hz.eq_or_lt with he|he
    · obtain ⟨C,hC⟩ := Set.finite_range b |>.bddBelow
      have hc := hn (b - C • (1 : ι → ℝ)) 0 (fun _ => le_rfl) (by
        intro i
        simp only [map_zero,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,Pi.one_apply,smul_eq_mul,mul_one]
        exact sub_nonneg.mpr (hC (Set.mem_range_self i)))
      rw [map_sub,map_smul,smul_eq_mul,← he,mul_zero,sub_zero] at hc
      linarith only [hp,he,hc]
    exact he
  exact ⟨f,ha,h1,hn⟩

omit [Fintype κ] in
theorem strict_farkas (h : b ∉ feasible A) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i * b i) ≤ 0 ∧ 0 < ∑ i, p i ∧
      ∀ w : κ → ℝ, (∀ i, 0 ≤ w i) → 0 ≤ ∑ i, p i * A w i := by
  obtain ⟨f,hb,hp,hn⟩ := separate h
  let p (i : ι) := f (Pi.single i 1)
  have he (x : ι → ℝ) : (∑ i, p i * x i) = f x := by
    have hh : ∑ i, x i • (Pi.single i 1 : ι → ℝ) = x := by
      ext i
      simp [sum_apply,Pi.single_apply]
    conv => rhs; rw [← hh,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨p,fun i => hn _ 0 (fun _ => le_rfl) (by
    intro j; simp [Pi.single_apply]; split <;> simp),by rw [he]; exact hb,?_,?_⟩
  · simpa only [Pi.one_apply,mul_one] using hp.trans_eq (he 1).symm
  intro w hw
  rw [he]
  exact hn _ w hw (fun _ => le_rfl)

end
end Leech24.Cycles
