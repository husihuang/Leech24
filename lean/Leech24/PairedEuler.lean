import Leech24.TransformPairs

/-!
# Reciprocal scaling reverses the Euler operator
-/
namespace Leech24.Laguerre
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Intermediate Polynomial
open Real (pi exp)
variable {P H Q K : ℝ[X]} {s t a b x : ℝ}
variable (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem weighted_one (s : ℝ) : weighted L 1 s = thetaReal L s := by
  simp only [weighted,value,eval_one,one_mul,thetaReal,neg_mul]
  rfl

theorem paired_one : Paired 1 1 := by
  intro M _ _ s hs
  have hp := Real.pi_pos
  have hm := ZLattice.covolume_pos M MeasureTheory.volume
  have hr := real_transform M (EuclideanSpace.basisFun Ax ℝ) (z := fun _ => pi^2/s)
    (fun _ => by positivity)
  rw [theta_const,theta_const,div_div_cancel₀ (by positivity : pi^2 ≠ 0),
    Finset.prod_const,Finset.card_univ,show Fintype.card Ax = 12*2 by simp [Ax],
    pow_mul,Real.sqrt_sq (by positivity)] at hr
  rw [scaled,scaled,weighted_one,weighted_one,hr,rho]
  field_simp

theorem Paired.euler (hp : Paired P H) : Paired (D P) (-(D H)) := by
  intro M _ _ s hs
  have hπ := Real.pi_pos
  have h₁ := scaled_deriv M P hs
  have h₂ := scaled_deriv (recip M) H (by positivity : 0 < pi^2/s)
  have hr : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id' (0:ℝ)).neg
  have h₂' : HasDerivAt (fun t => scaled (recip M) H (pi^2/s*exp t))
      (scaled (recip M) (D H) (pi^2/s)) (-(0:ℝ)) := by rwa [neg_zero]
  have h₃ := (h₂'.comp 0 hr).const_mul (rho M)
  have he (t : ℝ) :
      scaled M P (s*exp t) = rho M * scaled (recip M) H (pi^2/s*exp (-t)) := by
    rw [hp M (by positivity),Real.exp_neg,div_mul_eq_div_div,div_eq_mul_inv (pi^2/s)]
  have h₄ := h₃.congr_of_eventuallyEq (Filter.Eventually.of_forall he)
  rw [scaled_neg]
  simpa using h₁.unique h₄

end
end Leech24.Laguerre
