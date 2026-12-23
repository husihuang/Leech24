import Leech24.LaguerrePairs

/-!
# Equation (9) with both scale factors and an arbitrary finite sequence
-/
namespace Leech24.Laguerre
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Intermediate Polynomial
open Real (pi exp)
variable {P H Q K : ℝ[X]} {s t a b x : ℝ}
variable (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]

def primal (t : Finset ℕ) (a : ℕ → ℝ) :=
  ∑ n ∈ t, C (a n / n.factorial) * family n
def oddSign (a : ℕ → ℝ) (n : ℕ) := (-1:ℝ)^n * a n

theorem paired_primal (t : Finset ℕ) (a : ℕ → ℝ) :
    Paired (primal t a) (primal t (oddSign a)) := by
  apply paired_sum
  intro n _
  have ht := (paired_family n).mul (a n/n.factorial)
  rw [← mul_assoc,← map_mul,mul_comm _ ((-1:ℝ)^n),← mul_div_assoc] at ht
  exact ht

def phi (P : ℝ[X]) (x : ℝ) := value P (p₀*x)
def stretch (b : ℝ) := b*(pi/p₀)^2

theorem Paired.transform (hp : Paired P H) (hs : 0 < s) :
    weighted L P s = rho L * (pi/s)^12 * weighted (recip L) H (pi^2/s) := by
  have hh := hp L hs
  rw [scaled,scaled] at hh
  apply mul_left_cancel₀ (pow_ne_zero 6 hs.ne')
  rw [hh]
  field_simp

theorem Paired.identity (hp : Paired P H) (hb : 0 < b) :
    ∑' v : L, phi P (q v.val/b) =
      rho L * (b*pi/p₀)^12 * ∑' w : recip L, phi H (stretch b*q w.val) := by
  have hc := p₀_pos
  have hh := hp.transform L (div_pos hc hb)
  rw [show pi/(p₀/b) = b*pi/p₀ by field_simp] at hh
  have he (x : ℝ) : p₀*(x/b) = p₀/b*x := by ring
  have he' (x : ℝ) : p₀*(stretch b*x) = pi^2/(p₀/b)*x := by unfold stretch; field_simp
  simp only [phi,he,he']
  exact hh

theorem equation9 (t : Finset ℕ) (a : ℕ → ℝ) (hb : 0 < b) :
    ∑' v : L, phi (primal t a) (q v.val/b) =
      rho L * (b*pi/p₀)^12 * ∑' w : recip L, phi (primal t (oddSign a)) (stretch b*q w.val) :=
  (paired_primal t a).identity L hb

end
end Leech24.Laguerre
