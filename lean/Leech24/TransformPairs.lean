import Leech24.PolyDerivative

/-!
# Linearity of the normalized Poisson identity
-/
namespace Leech24.Laguerre
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Intermediate Polynomial
open Real (pi exp)
variable {P H Q K : ℝ[X]} {s t a b x : ℝ}

def Paired (P H : ℝ[X]) :=
  ∀ (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L], ∀ {s : ℝ}, 0 < s →
    scaled L P s = rho L * scaled (recip L) H (pi^2/s)

variable (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]

theorem scaled_add (P Q : ℝ[X]) (hs : 0 < s) :
    scaled L (P+Q) s = scaled L P s + scaled L Q s := by
  simp only [scaled,weighted,value,eval_add,add_mul]
  rw [← mul_add]
  exact congrArg (s^6 * ·) ((poly_sum L P hs).tsum_add (poly_sum L Q hs))

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem scaled_mul (c : ℝ) (P : ℝ[X]) (s : ℝ) :
    scaled L (C c*P) s = c*scaled L P s := by
  simp only [scaled,weighted,value,eval_mul,eval_C,mul_assoc,tsum_mul_left]
  ring

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem scaled_neg (P : ℝ[X]) (s : ℝ) :
    scaled L (-P) s = -scaled L P s := by
  simpa using scaled_mul L (-1) P s

theorem Paired.add (hp : Paired P H) (hq : Paired Q K) : Paired (P+Q) (H+K) := by
  intro M _ _ t ht
  have hπ := Real.pi_pos
  rw [scaled_add M _ _ ht,scaled_add (recip M) _ _ (by positivity),hp M ht,hq M ht,mul_add]

theorem Paired.mul (hp : Paired P H) (c : ℝ) : Paired (C c*P) (C c*H) := by
  intro M _ _ t ht
  rw [scaled_mul,scaled_mul,hp M ht]
  ring

theorem Paired.neg (hp : Paired P H) : Paired (-P) (-H) := by simpa using hp.mul (-1)

end
end Leech24.Laguerre
