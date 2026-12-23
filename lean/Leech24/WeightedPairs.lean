import Leech24.FrameDiagonal

/-!
# Pair sums and the tangent estimate after removing the largest entry
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem Diagonal.tangent (a : Diagonal t s) (i : Ax) :
    (t i*c t i)/20 - 1/1600 ≤ t i^2*c t i := by
  have hc := a.c_pos i
  rcases le_total (t i) 0 with h | h
  · linarith only [mul_nonpos_of_nonpos_of_nonneg h hc.le,
      mul_nonneg (sq_nonneg (t i)) hc.le]
  linarith only [a.split i,mul_nonneg h hc.le,
    mul_nonneg (sq_nonneg (t i - 1/40)) hc.le]

theorem Diagonal.Z_lower (a : Diagonal t s) (m : Ax) :
    (t m)^2/(1+2*t m) + (Y₀ t - t m/(1+2*t m))/20 - 23/1600 ≤ Z₀ t := by
  let S := Finset.univ.erase m
  have hS : S.card = 23 := by
    rw [show S = Finset.univ.erase m by rfl, Finset.card_erase_of_mem (Finset.mem_univ m)]
    simp [Ax]
  have hi := Finset.sum_le_sum (s := S) fun i _ => a.tangent i
  rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,hS,nsmul_eq_mul] at hi
  unfold S at hi
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ m),Finset.sum_erase_eq_sub (Finset.mem_univ m)] at hi
  change ((Y₀ t - t m * c t m)/20 - ↑(23:ℕ)*(1/1600)) ≤ Z₀ t - t m^2 * c t m at hi
  rw [div_eq_mul_inv (t m^2),div_eq_mul_inv (t m)]
  unfold c at hi
  push_cast at hi
  linarith only [hi]

theorem sum_weighted_sq (t : Ax → ℝ) (x : ℝ) :
    (∑ i, c t i * (x+t i)^2) = X₀ t*x^2 + 2*Y₀ t*x + Z₀ t := by
  rw [X₀,Y₀,Z₀,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_pair_sq (t : Ax → ℝ) :
    (∑ i, ∑ j, c t i*c t j*((t i+t j)^2/4)) = (X₀ t*Z₀ t + Y₀ t^2)/2 := by
  have hi (i : Ax) :
      (∑ j, c t i*c t j*((t i+t j)^2/4)) = c t i/4*(X₀ t*(t i)^2+2*Y₀ t*t i+Z₀ t) := by
    rw [← sum_weighted_sq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have he : X₀ t*Z₀ t + Y₀ t^2 = X₀ t*Z₀ t + Y₀ t*Y₀ t := by ring
  rw [he,Finset.sum_congr rfl (fun i _ => hi i)]
  calc
    _ = (X₀ t * ∑ i, t i ^ 2 * c t i)/4 + (Y₀ t * ∑ i, t i * c t i)/2 +
        (Z₀ t * ∑ i, c t i)/4 := by
      simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      change X₀ t * Z₀ t/4 + Y₀ t * Y₀ t/2 + Z₀ t * X₀ t/4 = _
      ring

end
end Leech24.Extraction
