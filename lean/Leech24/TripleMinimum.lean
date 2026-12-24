import Leech24.TripleCoordinates
import Leech24.Frobenius

/-!
# The endpoint lattice has minimum distance two and full rank
-/
namespace Leech24.TripleTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Real
variable {x y : Space} {j : Ax} {z : ZVec}

theorem q_place (z : ZVec) : q (place z) = ∑ i, (d i * (z i:ℝ))^2 := by
  rw [q,← real_inner_self_eq_norm_sq,coords_inner]
  simp only [place_apply,sq]

theorem term (i : Ax) (z : ZVec) (h : z i ≠ 0) :
    d i ^ 2 ≤ (d i * (z i:ℝ))^2 := by
  have hz : (1:ℝ) ≤ (z i:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ (z i)^2 by
      have h₀ : (z i)^2 ≠ 0 := pow_ne_zero _ h
      have h₁ := sq_nonneg (z i)
      omega)
  rw [mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) hz

theorem coord (i : Ax) (z : ZVec) : (d i * (z i:ℝ))^2 ≤ q (place z) := by
  rw [q_place]
  exact single_le_sum (f := fun i => (d i * (z i:ℝ))^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

theorem odd_bound (hz : same z) (h : ¬2 ∣ z 0) : 4 ≤ q (place z) := by
  let s : Finset Ax := {0,1,2}
  have ht (i : Ax) (hi : i ∈ s) : d i^2 ≤ (d i * (z i:ℝ))^2 := by
    have hh : i.val < 3 := by
      simp only [s,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> decide
    have := hz i hh
    exact term i z (by omega)
  rw [q_place]
  calc
    (4:ℝ) = ∑ i ∈ s, d i^2 := by
      have he : s.card = 3 := by decide +kernel
      have hs : (∑ i ∈ s, d i ^ 2) = ∑ _ ∈ s, (4/3:ℝ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [d_sq,if_pos]
        simp only [s,mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> decide
      rw [hs,sum_const,he]
      norm_num
    _ ≤ ∑ i ∈ s, (d i*(z i:ℝ))^2 := sum_le_sum ht
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem minimum : MinSq (lattice : Set Space) 4 := by
  rintro _ ⟨z,hz,rfl⟩ hn
  have h : z ≠ 0 := by rintro rfl;exact hn (map_zero _)
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact h (funext hh)
  by_cases h₀ : 2 ∣ z 0
  · refine le_trans ?_ (coord i z)
    by_cases hs : i.val < 3
    · have := hz i hs
      have hh : z i ≤ -2 ∨ 2 ≤ z i := by omega
      have ht : (4:ℝ) ≤ (z i:ℝ)^2 := by
        exact_mod_cast (show (4:ℤ) ≤ (z i)^2 by rcases hh with h|h <;> nlinarith)
      rw [mul_pow,d_sq,if_pos hs]
      linarith
    simpa only [d_sq,if_neg hs] using term i z hi
  exact odd_bound hz h₀

instance : DiscreteTopology lattice := discrete_of_min lattice (by norm_num : (0:ℝ) < 4) minimum

theorem placed_basis (i : Ax) : place (unitZ i) = d i • basisVec i := by
  ext j
  rw [place_apply,PiLp.smul_apply,smul_eq_mul,basis_at]
  by_cases h : j = i <;> simp [h,unitZ,Pi.single_apply]

instance full : IsZLattice ℝ lattice where
  span_top := by
    let G := Submodule.span ℝ (lattice : Set Space)
    have ht (i : Ax) : basisVec i ∈ G := by
      have hh := G.smul_mem ((2*d i)⁻¹) (Submodule.subset_span (twice_unit i))
      rw [← two_smul ℝ,placed_basis,smul_smul 2,inv_smul_smul₀
        (mul_pos (by norm_num) (d_pos i)).ne'] at hh
      exact hh
    apply top_unique
    intro x _
    rw [← basis_sum x]
    exact G.sum_mem fun i _ => G.smul_mem _ (ht i)

end
end Leech24.TripleTest
