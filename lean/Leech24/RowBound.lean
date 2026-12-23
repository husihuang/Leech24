import Leech24.SevenGenerator

/-!
# An off-diagonal row bound for every subset, equation (B0)
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {i : Ax}

structure MetricWindow (F : Space →ₗ[ℝ] V)  : Prop extends LayerControl F where
  frob : frobSq F ≤ (3/4)^2
  sum : budget F < 0.745
  lower : ∀ i, -0.01 ≤ devDiag F i
  upper : ∀ i, devDiag F i ≤ 0.185
  spectral : ∀ x, 0.49*q x ≤ q (F x)

def rowLimit (k : ℕ) (r : ℝ) := k*r^2+(2*r+0.185)*(0.745-r)

theorem equation_B0 (hN : ExactGrid N) (hF : LargeImage N F) (h : MetricWindow F)
    (i : Ax) (s : Finset Ax) (hs : i ∉ s) :
    4 * (∑ j ∈ s, ⟪F (basisVec i),F (basisVec j)⟫^2) ≤ rowLimit s.card (extra F i) := by
  let r := extra F i
  have hr : 0 ≤ r := extra_nonneg F i
  have h₁ (j : Ax) (hj : j ∈ s) :
      4*⟪F (basisVec i),F (basisVec j)⟫^2 ≤ r^2+(2*r+0.185)*extra F j := by
    have hu : extra F j ≤ 0.185 := max_le (h.upper j) (by norm_num)
    have hh : 2*|⟪F (basisVec i),F (basisVec j)⟫| ≤ r+extra F j :=
      off_diag hN hF (fun he => hs (he.symm ▸ hj))
    have ht := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow,sq_abs] at ht
    nlinarith [mul_le_mul_of_nonneg_left hu (extra_nonneg F j)]
  have hu := cost_le F (insert i s)
  rw [cost,Finset.sum_insert hs] at hu
  have hv : ∑ j ∈ s, extra F j ≤ 0.745-r := by unfold r; linarith [h.sum]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hv (by positivity))

theorem row_margin {t : ℝ} (hl : -0.01 ≤ t) (hu : t ≤ 0.185) :
    rowLimit 23 (max t 0) < 4*0.49*((1+t)^2*(5/4)-(1+t)) := by
  unfold rowLimit
  rcases le_total 0 t with ht|ht
  · rw [max_eq_left ht]
    norm_num
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hu)]
  · rw [max_eq_right ht]
    norm_num
    nlinarith [sq_nonneg t]

def residualRow (F : Space →ₗ[ℝ] V) (i : Ax) : Space :=
  WithLp.toLp 2 (fun j => if j=i then 0 else ⟪F (basisVec i),F (basisVec j)⟫)

theorem residualRow_sq (F : Space →ₗ[ℝ] V) (i : Ax) :
    q (residualRow F i) = ∑ j ∈ Finset.univ.erase i, ⟪F (basisVec i),F (basisVec j)⟫^2 := by
  rw [q_coord,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have he : residualRow F i i = 0 := if_pos rfl
  rw [he,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact congrArg (fun a : ℝ => a^2) (show residualRow F i j = ⟪F (basisVec i),F (basisVec j)⟫
    from if_neg (Finset.mem_erase.mp hj).1)

end
end Leech24.Frame
