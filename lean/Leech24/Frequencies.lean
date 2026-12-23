import Leech24.ThetaInclusion
import Leech24.SpectralProduct

/-!
# The complex sum in the original lattice coordinates
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}
variable {D H N L : Submodule ℤ Space} {x u : Space}
variable {P : Space ≃L[ℝ] Space}
open Complex (I)

def p₀ : ℝ := 3141592653589793/1000000000000000
def p₁ : ℝ := 3141592653589794/1000000000000000
theorem p₀_pos : 0 < p₀ := by norm_num [p₀]

def term (a f x : ℝ) := Complex.exp (-((a:ℂ) - I*f) * (↑(x/2:ℝ) : ℂ))
def channel (L : Submodule ℤ Space) (a f : ℝ) := ∑' x : L, term a f (q x.val)
def amplitude (L : Submodule ℤ Space) (a f : ℝ) := (a/(2*p₀))^12 * ‖channel L a f‖

def reindex (h : Represents N P L) : N ≃ L :=
  Equiv.ofBijective (fun x => (⟨T P x.val,(h _).mp x.property⟩ : L))
    ⟨fun _ _ he => Subtype.ext ((T P).injective (congrArg (fun y : L => y.val) he)),
    fun y => by
      obtain ⟨x,hx,he⟩ := h.onto _ y.property
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩

theorem channel_term (h : Represents N P L) (hg : Diagonalizes P.toLinearMap b r)
    (a f : ℝ) (x : N) :
    term a f (q (reindex h x).val) = kernelTerm (ofONB b) r a f x.val := by
  change term a f (q (sqrt 2 • P.toLinearMap x.val)) = _
  rw [q_smul,Real.sq_sqrt (by norm_num),hg.form,term,mul_div_cancel_left₀ _ two_ne_zero]
  rfl

theorem channel_eq (h : Represents N P L) (hg : Diagonalizes P.toLinearMap b r)
    (a f : ℝ) : channel L a f = oscillatoryTheta (ofONB b) r a f N := by
  rw [channel,← (reindex h).tsum_eq]
  exact tsum_congr (channel_term h hg a f)

end
end Leech24.Intermediate
