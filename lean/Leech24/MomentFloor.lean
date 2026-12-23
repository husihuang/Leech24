import Leech24.CenteredMoments

/-!
# A lower bound on the second moment of any admissible layer
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : Space →ₗ[ℝ] V} {l : ℝ}

def total (x : ι → Space) (p : ℝ → ℝ) := ∑ i, ∑ j, p ⟪x i,x j⟫

theorem centered_total (x : ι → Space) (hx : ∀ i, q (x i) = 1) :
    total x (fun t => t^2-momentFloor l) =
      q (∑ i, centeredPoint (x i)) -
      (Fintype.card ι * scaledBias l)^2 / (273/500) := by
  have hh : q (∑ i, centeredPoint (x i)) = total x (fun t => t^2-1/24) := by
    rw [q,← real_inner_self_eq_norm_sq,sum_inner,total]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ => centered_pair (hx i) (hx j)
  rw [hh]
  simp only [total,momentFloor,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

theorem LayerControl.moment (h : LayerControl F) (hl : 0 < l) (hu : l < 9/5)
    (x : ι → Space) (hx : ∀ i, q (x i) = 1) (hm : ∀ i, 2/l ≤ q (F (x i))) :
    0 ≤ total x (fun t => t^2-momentFloor l) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.bias (hx i) (hm i))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← inner_sum] at hh
  let y := ∑ i, centeredPoint (x i)
  have he := real_inner_mul_inner_self_le (traceFree F) y
  rw [← sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  have hp := bias_positive hl hu
  have ht := (pow_le_pow_left₀ (by positivity) hh 2).trans
    (he.trans (mul_le_mul_of_nonneg_right h.spread (q_nonneg y)))
  rw [centered_total x hx,sub_nonneg,div_le_iff₀ (by norm_num : (0:ℝ) < 273/500)]
  change _ ≤ q y * _
  rw [q]
  linarith

def unitDir (l : ℝ) (x : Space) := (Real.sqrt l)⁻¹ • x

theorem unit_q (l : ℝ) (hl : 0 < l) (x : Space) :
    q (unitDir l x) = q x / l := by
  rw [unitDir,q_smul,inv_pow,Real.sq_sqrt hl.le,div_eq_mul_inv,mul_comm]

theorem unit_sep (hl : 0 < l) {x y : Space} (hx : q x = l) (hy : q y = l) :
    ⟪unitDir l x,unitDir l y⟫ = 1-q (x-y)/(2*l) := by
  rw [unitDir,unitDir,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
    inv_pow,Real.sq_sqrt hl.le,q_sub,hx,hy]
  field_simp
  ring

theorem LayerControl.units (h : LayerControl F) (hl : 0 < l) (hu : l < 9/5)
    (x : ι → Space) (hx : ∀ i, q (x i) = l) (hm : ∀ i, 2 ≤ q (F (x i))) :
    0 ≤ total (fun i => unitDir l (x i)) (fun t => t^2-momentFloor l) := by
  apply h.moment hl hu
  · intro i; rw [unit_q _ hl,hx,div_self hl.ne']
  · intro i
    rw [unitDir,map_smul,q_smul,inv_pow,Real.sq_sqrt hl.le,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hm i) hl.le

end
end Leech24.Frame
