import Leech24.DensityBand
import Leech24.Mixture

/-!
# A polynomial lower bound on the rescaled margin
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

variable {G : List Tone} {p : Plan} {A : PairData} {w : ℕ} {c : ℚ}

namespace Band

def credit (B : Band) (p : Plan) (A : PairData) (G : List Tone) (t : ℝ) :=
  B.den t * (mixPoly B G).value t - B.charge p A t

def creditForm (B : Band) (p : Plan) (A : PairData) (G : List Tone) (r : ℤ) (z : Form) :=
  Form.sub r ((B.denForm r z).mul ((mixPoly B G).form r z)) (B.chargeForm p A r z)

theorem credit_ok (B : Band) (p : Plan) (A : PairData) (G : List Tone) :
    Form.Realizes (B.creditForm p A G) (B.credit p A G) :=
  fun h => ((B.den_ok h).mul ((mixPoly B G).realizes h)).sub (B.charge_ok p A h)

theorem credit_cont (B : Band) (p : Plan) (A : PairData) (G : List Tone) :
    Continuous (B.credit p A G) :=
  (B.cont_den.mul (mixPoly B G).cont).sub (B.charge_cont p A)

theorem credit_le (hp : p.Valid) (hc : B.bounds p = true) (hm : mixCheck B G = true)
    (hn : 0 ≤ B.dist t) (hb : InBand p.gap B.a B.b (B.dist t)) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < B.den t ∧ B.credit p A G t ≤ B.den t * Real.exp (p₀*B.x t) *
      (gstar G (B.x t) - A.P (B.x t)*Real.exp (-(p₀*B.x t)) - p.side B.s (B.dist t)) := by
  obtain ⟨h₁,h₂⟩ := B.upper_cost hp hc hn hb ht
  have hu := mul_le_mul_of_nonneg_left (mix_lower hm ht) h₁.le
  have he : Real.exp (p₀*B.x t) * Real.exp (-(p₀*B.x t)) = 1 := by rw [← Real.exp_add]; simp
  refine ⟨h₁,?_⟩
  rw [credit,charge]
  linarith only [hu,h₂,congrArg (fun x => B.den t * A.P (B.x t) * x) he]

end Band
end
end Leech24.Radial
