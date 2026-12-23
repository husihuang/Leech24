import Leech24.RecoverMarks

/-!
# A bijection proving both directions of (D5)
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

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}

def Admissible (H : Hole Standard.Λ (Fin r) (Fin n)) (k : ℕ)
    (m : Fin r → Fin n → ℕ) : Prop :=
  balancedMarks m k ∧ (∑ a, rowEnergy (m a)) = sqRadius n k ∧
    H.center + reconstruct H m ∈ Standard.Λ

theorem from_marks (hf : Family r n) (hg : IsGram H.y) (hk : 0 < k)
    (hm : Admissible H k m) : Level H (reconstruct H m) k := by
  have he := (reconstruct_norm hf hg m).trans hm.2.1
  refine ⟨⟨hm.2.2,fun a i h => ?_⟩,he⟩
  rw [h,H.radius,sqRadius] at he
  have hp : 0 < 2*(k:ℝ)/n := by have := len_pos n; positivity
  linarith only [he,hp]

theorem to_marks (hf : Family r n) (hg : IsGram H.y) (hx : Level H x k) :
    ∃ m, Admissible H k m ∧ reconstruct H m = x := by
  obtain ⟨m,ht,hm⟩ := indices hx
  have he := reconstruct_eq hf hg (k := k) (m := m) ht hm
  refine ⟨m,⟨ht,?_,?_⟩,he⟩
  · rw [← reconstruct_norm hf hg,he,hx.2]
  rw [he]; exact hx.1.1

theorem eq_D5 (hf : Family r n) (hg : IsGram H.y) (hk : 0 < k) :
    Set.BijOn (reconstruct H) {m | Admissible H k m} {x | Level H x k} := by
  refine ⟨fun _ hm => from_marks hf hg hk hm,?_,fun _ hx => to_marks hf hg hx⟩
  exact fun _ hm _ hm' he => reconstruct_injective hf hg hm.1 hm'.1 he

theorem row_energy_formula (f : Fin n → ℕ) (hk : ∑ i, f i = k) :
    12*n*rowEnergy f = ((n:ℝ)^2-1)*k^2 -
      6 * ∑ i, ∑ j, (f i:ℝ)*f j*((i-j).val:ℝ)*(n-(i-j).val:ℝ) := by
  have hn : (n:ℝ) ≠ 0 := (len_pos n).ne'
  have he : ((n:ℝ)^2-1)*k^2 =
      ∑ i, ∑ j, ((n:ℝ)^2-1)*(f i:ℝ)*f j := by
    simp only [← mul_sum,← sum_mul,← Nat.cast_sum,hk]
    ring
  rw [he,rowEnergy,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [green,ExteriorBounds.numerator]
  push_cast
  field_simp

end
end Leech24.Intrusion
