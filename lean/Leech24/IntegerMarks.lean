import Leech24.PairEnergy
import Leech24.MarkResidues

/-!
# The exact Diophantine test for every cycle configuration in Appendix D.7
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

variable {p : Fin r → Fin k → Fin n}

theorem whole_energy (hf : Family r n) (hp : ∀ a, Monotone (p a)) :
    12*n*(∑ a, rowEnergy (hist (p a))) =
      24*((n:ℝ)+1)*k^2 - 12*∑ a, (lineCost (p a):ℝ) := by
  have he (a : Fin r) :
      12*n*rowEnergy (hist (p a)) =
        ((n:ℝ)^2-1)*k^2-12*lineCost (p a) := by
    rw [row_energy_formula _ (hist_card _),sep_hist hf (hp a)]
    ring
  rw [mul_sum]
  simp only [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  have hd := congrArg (fun t : ℝ => (t-r)*(n+1)*k^2) hf.dim
  dsimp only at hd
  linarith only [hd]

theorem energy_test (hf : Family r n) (hp : ∀ a, Monotone (p a)) :
    (∑ a, rowEnergy (hist (p a))) = sqRadius n k ↔
    (∑ a, lineCost (p a)) + 2*(n+k) = 2*(n+1)*k^2 := by
  have hn := (len_pos n).ne'
  have he := whole_energy hf hp
  rw [← mul_right_inj' (show (12:ℝ)*n ≠ 0 from mul_ne_zero (by norm_num) hn),he]
  have he' : 12*n*sqRadius n k = 24*((n:ℝ)+k) := by
    unfold sqRadius
    field_simp
    ring
  rw [he']
  have hh : (∑ a, lineCost (p a)) + 2*(n+k) = 2*(n+1)*k^2 ↔
      (∑ a, (lineCost (p a):ℝ)) + 2*(n+k:ℝ) = 2*((n:ℝ)+1)*k^2 := by
    norm_cast
  rw [hh]
  constructor <;> intro h <;> linarith only [h]

theorem mark_test (hf : Family r n) (hp : ∀ a, Monotone (p a)) :
    Admissible H k (fun a => hist (p a)) ↔
    (∑ a, lineCost (p a)) + 2*(n+k) = 2*(n+1)*k^2 ∧
    remainderSum H k (fun a => hist (p a)) = 0 := by
  have hm : balancedMarks (fun a => hist (p a)) k := fun _ => hist_card _
  rw [Admissible,and_iff_right hm,energy_test hf hp,membership_iff hf hm]

end
end Leech24.Intrusion
