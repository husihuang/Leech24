import Leech24.TwoDistances
import Leech24.SingleDensity

/-!
# A prescribed second-shell point can enter under the density constraint
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}
variable {c g : Fin r} {v w f : Space} {B : ℝ}
variable {D : Directions H x}

def magnitude (n : ℕ) : ℝ := if n = 7 then 1/20 else 3/50
def firstBound (n : ℕ) : ℝ := if n = 7 then 1577/17875 else 21257/150150
def secondBound (n : ℕ) : ℝ := if n = 7 then 10613/500500 else 21949/4504500

omit [NeZero n] [NeZero r] in
theorem numbers (hc : Compact r n) :
    let B := magnitude n
    0 < B ∧ B ≤ 3/50 ∧
    0.022 + 28*B/5 = (if n = 7 then 0.302 else 0.358) ∧
    0.999*(2+2/n) - 56*B/n + 82*B^2/1.001 = 2 + firstBound n ∧
    1.001*(2+4/n) - 112*B/n + 82*B^2/1.001 = 2 - secondBound n ∧
    0 < firstBound n ∧ 0 < secondBound n := by
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [magnitude,firstBound,secondBound]

theorem density_intrusion (hc : Compact r n) (hg : IsGram H.y) (hx : Level H x 2) :
    ∃ (P : Space ≃L[ℝ] Space) (d : Space),
      Packing.packingRadius (Stability.deform P) = 1 ∧
      0.85 < Extraction.rho (Stability.deform P) ∧
      traceH P.toLinearMap = (if n = 7 then 0.302 else 0.358) ∧
      (∀ a i, 2.001 ≤ distanceSq P d (H.y a i) - q d) ∧
      (∀ y, Level H y 1 → 2 + firstBound n ≤ distanceSq P d y) ∧
      distanceSq P d x ≤ 2 - secondBound n ∧
      0 < firstBound n ∧ 0 < secondBound n := by
  obtain ⟨D⟩ := hc.directions hg hx
  obtain ⟨hp,hu,ht,h1,h2,hl⟩ := numbers hc
  obtain ⟨P,h⟩ := two_axis D hp hu
  exact ⟨P,shifted P D (magnitude n),h.packing,(density_iff P).mpr h.density,
    h.trace.trans ht,h.nearest,fun _ hy => h1.symm.trans_le (h.first hy),
    (h.second hx).trans_eq h2,hl⟩

end
end Leech24.Intrusion
