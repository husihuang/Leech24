import Leech24.WalkChecks
import Leech24.SquareCertificate

/-!
# Expectation of one quartic at a weighted site
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {y₀ : I → Space} {a : I → ℝ} {E : I → I → ℝ} {p h : I}

open Cycles
variable [NeZero n] {f : Fin n → ℝ} {e : Fin n}

def expected (D : Data) (F : Quart) (d : Ax → ℝ) : ℝ :=
  156 * ((F.a:ℝ) + (F.c:ℝ) / 16 * (kSecond d * D.p2) +
    (F.d:ℝ) / 64 * (kThird d * D.p3) +
    (F.e:ℝ) / 256 * (3*kPair d*D.p2^2 + kFourth d*D.p4))

theorem Moments.expected_quart {v : Aut → ℝ} {D : Data}
    (h : Moments d D.p2 D.p3 D.p4 v) (F : Quart) :
    av (fun g => F.atSite (2 + v g)) = expected D F d := by
  have step (x : ℝ) : F.atSite (2+x) = 156*((F.a:ℝ) + (F.b:ℝ)/4*x +
      (F.c:ℝ)/16*x^2 + (F.d:ℝ)/64*x^3 + (F.e:ℝ)/256*x^4) := by
    unfold Quart.atSite Cycles.star Quart.value
    ring
  simp only [step,av_mul,av_add,av_const,h.first,h.second,h.third,h.fourth]
  unfold expected
  ring

def readings (b : OB) (d : Ax → ℝ) (y : Fin n → Space) (g : Aut) (i : Fin n) :=
  2 + quad b d (g.val (y i))

theorem observe_readings (s : Sample) (b : OB) (d : Ax → ℝ) (y : Fin n → Space) (g : Aut) :
    observe s (readings b d y g) = 2 + siteValue b d (weight n s) y g := by
  simp only [observe,readings,mul_add,sum_add_distrib,← sum_mul,weight_sum,one_mul,siteValue]

variable {T : Sample → Triplet} {Y : Fin n → Space}

theorem Checks.obs (h : Checks n T) (b : OB) (hd : ∑ i, d i = 0)
    (hy : GramOf Y (castMat Cycles.edge)) (hq : ∀ i, q (Y i) = 2)
    (s : Sample) (F : Quart) :
    av (fun g => F.atSite (observe s (readings b d Y g))) =
      expected ((T s).toData (s.den n)) F d := by
  have hh := site_moments b hd (weight_sum n s) hy hq
  rw [h.eq s] at hh
  simp only [observe_readings]
  exact hh.expected_quart F

end
end Leech24.Symmetry
