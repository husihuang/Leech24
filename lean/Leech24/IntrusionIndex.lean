import Leech24.IntrusionParameters

/-!
# The shell parameter and the integer marks of a prescribed outer point
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

def param (n k : ℕ) := (k:ℝ)/(2*n+k)

theorem param_small (hk : 1 ≤ k) (hu : 7*k ≤ 2*n) : Small (param n k) := by
  have hp : 0 < k := hk
  have hn := len_pos n
  unfold param
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  have he : 7*(k:ℝ) ≤ 2*n := by exact_mod_cast hu
  linarith only [he]

theorem param_mass (n k : ℕ) [NeZero n] : mass (param n k) = (k:ℝ)/n := by
  have hn := len_pos n
  have hp : 0 < 2*(n:ℝ)+k := by positivity
  unfold mass param
  have he : 1-(k:ℝ)/(2*n+k) = 2*n/(2*(n:ℝ)+k) := by field_simp; ring
  rw [he]; field_simp

omit [NeZero r] in
theorem param_length (hx : Level H x k) : q x = lengthSq (param n k) := by
  rw [lengthSq,param_mass,hx.2,sqRadius,mul_div_assoc]

theorem indices (hx : Level H x k) : ∃ m : Fin r → Fin n → ℕ,
    (∀ a, ∑ i, m a i = k) ∧ ∀ a i, ⟪x,H.y a i⟫ = k/(n:ℝ)-m a i := by
  obtain ⟨j,m,_,hq,hs,hm⟩ := H.shell standard_min standard_even hx.1.1 hx.1.2
  rw [hx.2,sqRadius,Fintype.card_fin] at hq
  have he : j = k := by
    have hn := (len_pos n).ne'
    field_simp at hq
    exact_mod_cast (show (j:ℝ) = k by linarith only [hq])
  subst j
  exact ⟨m,hs,by simpa only [Fintype.card_fin] using hm⟩

theorem empty_index (hx : Level H x k) (hu : k < n) (a : Fin r) :
    ∃ i, ⟪x,H.y a i⟫ = k/(n:ℝ) := by
  obtain ⟨m,ht,hm⟩ := indices hx
  by_contra! h
  have hh : ∀ i, 1 ≤ m a i := by
    intro i
    by_contra! he
    exact h i (by rw [hm,show m a i = 0 by omega,Nat.cast_zero,sub_zero])
  have hl := sum_le_sum (s := univ) fun i _ => hh i
  simp [ht,not_le.mpr hu] at hl

theorem distance_lower (hy : H.center + y ∈ Standard.Λ) : 2 ≤ q y := by
  rcases le_total (q y) 2 with h|h
  · obtain ⟨a,i,rfl⟩ := (H.nearest_iff standard_min standard_even hy).mp h
    exact (H.radius a i).ge
  exact h

omit [NeZero n] [NeZero r] in
theorem diff_mem (hx : H.center + x ∈ Standard.Λ) (hy : H.center + y ∈ Standard.Λ) :
    x-y ∈ Standard.Λ := by
  simpa only [add_sub_add_left_eq_sub] using Standard.Λ.sub_mem hx hy

omit [NeZero n] [NeZero r] in
theorem diff_min (hx : H.center + x ∈ Standard.Λ) (hy : H.center + y ∈ Standard.Λ)
    (hne : y ≠ x) : 4 ≤ q (x-y) :=
  standard_min _ (diff_mem hx hy) (sub_ne_zero.mpr hne.symm)

end
end Leech24.Intrusion
