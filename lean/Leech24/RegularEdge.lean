import Leech24.EdgeTangent

/-!
# The strict regular case, including the exact power comparison
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
variable (P : Diagram) {i j : Node}

open Real

theorem regular_power :
    1 < ((1+p*m)/(p+1))^(p+1) / m^p := by
  have hm : 0 < m := by norm_num [m]
  have hv : 0 < (1+p*m)/(p+1) := by norm_num [p,m]
  have hn : 0 < m^p := rpow_pos_of_pos hm _
  rw [lt_div_iff₀ hn,one_mul]
  have hq : (m^p)^2 < (((1+p*m)/(p+1))^(p+1))^2 := by
    rw [← rpow_mul_natCast hm.le,← rpow_mul_natCast hv.le]
    rw [show p*(↑(2:ℕ) : ℝ) = (↑(23:ℕ) : ℝ) by norm_num [p],
      show (p+1)*(↑(2:ℕ) : ℝ) = (↑(25:ℕ) : ℝ) by norm_num [p],
      rpow_natCast, rpow_natCast]
    norm_num [p,m]
  nlinarith [rpow_pos_of_pos hv (p+1)]

theorem regular_x (hz : P.Z = 0) (h : i ≠ j) : P.x i j = 1/24 := by
  let f : Edges := fun k l => P.δ k l ^ 2
  have hn k : 0 ≤ row f k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : f i j ≤ ∑ k, row f k := by
    exact (Finset.single_le_sum (s := others i) (f := f i) (fun _ _ => sq_nonneg _)
      (mem_others.mpr h.symm)).trans (Finset.single_le_sum (f := row f)
        (fun k _ => hn k) (Finset.mem_univ i))
  have hh : (∑ k, row f k) / 25 / 24 = 0 := hz
  change (P.x i j - 1/24)^2 ≤ _ at hv
  nlinarith

theorem regular_h (hz : P.Z = 0) (i : Node) : P.h i = 0 := by
  rw [← P.row_δ,row]
  exact Finset.sum_eq_zero fun j hj => sub_eq_zero.mpr (P.regular_x hz (Ne.symm (mem_others.mp hj)))

theorem regular_D (hz : P.Z = 0) : P.D = 0 := by
  rw [D,show P.h = fun _ => 0 from funext (P.regular_h hz),av_const,neg_zero]

theorem regular_ell (hz : P.Z = 0) (h : i ≠ j) {k : Node} (hk : k ∈ rest i j) :
    P.ell i j k = 0 := by
  obtain ⟨h₁,h₂⟩ := mem_rest.mp hk
  rw [ell,ray,center,H,δ,P.regular_h hz,P.regular_h hz,P.regular_x hz h,
    P.regular_x hz h₂.symm,P.regular_x hz h₁.symm]
  norm_num

theorem regular_F (hz : P.Z = 0) (h : i ≠ j) :
    P.F i j = ((1+p*m)/(p+1))^(p+1) / m^p := by
  have he : edgeV (1/24) = (1+p*m)/(p+1) := by
    norm_num [edgeV,edgeG,edgeE,edgeL,sqCost,edgeJ,shift]
  rw [F,U,V,P.regular_x hz h,he,edgeU,shift,sub_self,mul_zero,add_zero]

theorem regular_prod (hz : P.Z = 0) (h : i ≠ j) : P.eProd i j = 1 := by
  refine Finset.prod_eq_one fun k hk => ?_
  rw [eScale,P.regular_ell hz h hk,mul_zero,sub_zero]

theorem regular_second (hz : P.Z = 0) (h : i ≠ j) (e : EdgeMom) :
    second (rest i j) (e.α/23) (e.β/23) (P.eScaled i j) ≤ 1 := by
  have hs := P.rescaled_loss h e
  have ht : P.restH i j = 0 := by simp [restH,P.regular_h hz]
  rw [ht,midRatio,P.regular_D hz,H,P.regular_h hz,P.regular_h hz,δ,
    P.regular_x hz h] at hs
  unfold p ζ at hs
  linarith [P.energy_nonneg i j]

end Diagram

end
end Leech24.Angle
