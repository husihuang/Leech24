import Leech24.PolySeries

/-!
# Logarithmic scaling of a normalized Gaussian
-/
namespace Leech24.Laguerre
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Intermediate Polynomial
open Real (pi exp)
variable {P H Q K : ℝ[X]} {s t a b x : ℝ}

def D (P : ℝ[X]) : ℝ[X] := (6-X)*P + X*derivative P

theorem D_eval (P : ℝ[X]) (x : ℝ) :
    (D P).eval x = (6-x)*P.eval x + x*(derivative P).eval x := by
  simp [D]

def packet (P : ℝ[X]) (s x : ℝ) := s^6 * value P (s*x)

theorem packet_deriv (P : ℝ[X]) (s x t : ℝ) :
    HasDerivAt (fun u => packet P (s*exp u) x) (packet (D P) (s*exp t) x) t := by
  have hd := (Real.hasDerivAt_exp t).const_mul s
  have he := hd.mul_const x
  have hh := (P.hasDerivAt _).comp t he
  have hg := (hd.fun_pow 6).mul (hh.mul he.neg.exp)
  convert hg using 1
  simp only [packet,value,D_eval,Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Nat.cast_ofNat]
  ring

theorem s_packet (P : ℝ[X]) (s x : ℝ) :
    packet P (s*exp 0) x = packet P s x := by rw [Real.exp_zero,mul_one]

end
end Leech24.Laguerre
