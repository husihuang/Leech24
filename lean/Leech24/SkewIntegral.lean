import Leech24.TransverseTrace
import Leech24.DirectionTest

/-!
# The weighted square and its five rational coefficients
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Extraction Symmetry Finset
variable {b : OrthonormalBasis Ax ℝ Space} {i : Ax} {d : Ax → ℝ}
variable {n k j : ℕ} {u h A K V G : ℝ}

namespace DirectionTest
variable (X : DirectionTest)

def a₀ := X.pp 0 0 + 2 * X.pq 0 2 / 312
def a₁ := (X.pp 0 0 - 24 * X.pp 1 0)/23
def b₀ := X.qq 0 2 / 312
def b₁ := (X.qq 0 2 - 24 * X.qq 1 2)/(23*312)
def c₀ := X.qq 0 3 / 2184

def integral (b : OB) (d : Ax → ℝ) (i : Ax) (u M : ℝ) :=
  avg (fun x => (1+u/23-24*u/23 * ⟪x,b i⟫^2 + quad b d x) *
    (M*X.p (⟪x,b i⟫^2) + X.line (⟪x,b i⟫^2) * quad b d x)^2)

set_option maxHeartbeats 800000 in
theorem integral_eval (b : OB) (hd : ∑ i, d i = 0) (hi : d i = 0) (u : ℝ) :
    X.integral b d i u (specPow d 2) =
      (specPow d 2)^2 * ((X.a₀:ℝ) + X.a₁*u) +
      specPow d 2 * ((X.b₀:ℝ) + X.b₁*u) + specPow d 3 * X.c₀ := by
  let M := specPow d 2
  trans (M^2*(1+u/23)) * avg (fun x => (⟪x,b i⟫^2)^0 * (X.p (⟪x,b i⟫^2) ^ 2) * quad b d x^0) +
    (-M^2*24*u/23) * avg (fun x => (⟪x,b i⟫^2)^1 * (X.p (⟪x,b i⟫^2) ^ 2) * quad b d x^0) +
    (M^2) * avg (fun x => (⟪x,b i⟫^2)^0 * (X.p (⟪x,b i⟫^2) ^ 2) * quad b d x^1) +
    (2*M*(1+u/23)) * avg (fun x => (⟪x,b i⟫^2)^0 * (X.p (⟪x,b i⟫^2) * X.line (⟪x,b i⟫^2)) * quad b d x^1) +
    (-2*M*24*u/23) * avg (fun x => (⟪x,b i⟫^2)^1 * (X.p (⟪x,b i⟫^2) * X.line (⟪x,b i⟫^2)) * quad b d x^1) +
    (2*M) * avg (fun x => (⟪x,b i⟫^2)^0 * (X.p (⟪x,b i⟫^2) * X.line (⟪x,b i⟫^2)) * quad b d x^2) +
    (1+u/23) * avg (fun x => (⟪x,b i⟫^2)^0 * (X.line (⟪x,b i⟫^2) ^ 2) * quad b d x^2) +
    (-24*u/23) * avg (fun x => (⟪x,b i⟫^2)^1 * (X.line (⟪x,b i⟫^2) ^ 2) * quad b d x^2) +
    (1) * avg (fun x => (⟪x,b i⟫^2)^0 * (X.line (⟪x,b i⟫^2) ^ 2) * quad b d x^3)
  · rw [← avg_mul,← avg_mul,← avg_mul,← avg_mul,← avg_mul,← avg_mul,← avg_mul,← avg_mul,← avg_mul,
        ← avg_add,← avg_add,← avg_add,← avg_add,← avg_add,← avg_add,← avg_add,← avg_add]
    unfold integral M
    apply avg_congr; intro x; ring
  have hz : momentQ b d 0 = 1 := by simp [momentQ,avg_const]
  rw [X.pp_eval b hi (by decide : 0+0+4 ≤ 5),
      X.pp_eval b hi (by decide : 1+0+4 ≤ 5),
      X.pp_eval b hi (by decide : 0+1+4 ≤ 5),
      X.pq_eval b hi (by decide : 0+1+3 ≤ 5),
      X.pq_eval b hi (by decide : 1+1+3 ≤ 5),
      X.pq_eval b hi (by decide : 0+2+3 ≤ 5),
      X.qq_eval b hi (by decide : 0+2+2 ≤ 5),
      X.qq_eval b hi (by decide : 1+2+2 ≤ 5),
      X.qq_eval b hi (by decide : 0+3+2 ≤ 5),hz,single_first,hd,centered_second b hd,centered_third b hd]
  unfold a₀ a₁ b₀ b₁ c₀ M m₂ m₃
  push_cast
  ring

theorem integral_nonneg (ha : admitted b d) (i : Ax) (u M : ℝ) :
    0 ≤ X.integral b (perpSpectrum d i u) i u M := by
  apply avg_nonneg
  intro z hz
  refine mul_nonneg ?_ (sq_nonneg _)
  rw [perpSpectrum_quad,unit_q hz]
  linarith only [ha z hz]

theorem inequality (ha : admitted b d) (hd : ∑ i, d i = 0) (hi : d i = -u) :
    let M := 312*varD d - (24/23)*u^2
    0 ≤ M^2 * ((X.a₀:ℝ) + X.a₁*u) + M * ((X.b₀:ℝ) + X.b₁*u) +
      (2184*thirdD d - (3/23)*312*u*varD d + (600/529)*u^3) * X.c₀ := by
  have hh := X.integral_nonneg ha i u (specPow (perpSpectrum d i u) 2)
  rw [X.integral_eval b (perpSpectrum_trace hd i u) (perpSpectrum_axis hi),
      perpSpectrum_sq hd hi,perpSpectrum_cube hd hi] at hh
  exact hh

end DirectionTest

end
end Leech24.Rigidity
