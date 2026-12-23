import Leech24.RayleighAxis
import Leech24.StretchTable

/-!
# Combining the frame table with the angle bound to prove (C14) and (C15)
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {K : ℝ}

open Real (sqrt)
variable {z u p : Space} {t : Ax → ℝ} {σ : ℝ}

namespace Strain

def J (S : Strain T) := 1/S.μ

theorem inv_id (S : Strain T) : S.μ * S.J = 1 := by
  rw [J,mul_one_div,div_self S.pos.ne']

theorem axis_lower (S : Strain T) (i : Ax) :
    ∃ w b, EightBasis w b ∧ ∃ j, S.μ*(S.δ i - 1.3) ≤ 2*changeQ T b j := by
  obtain ⟨w,b,hb,j,hj⟩ := axis_approx (v := S.basis i) (by simp [q,S.basis.norm_eq_one])
  have he := S.rayleigh (b j) i
  have hh := (mul_le_mul_of_nonneg_left hj (by linarith [S.above i] : 0 ≤ S.δ i+3.3)).trans he
  have hq : q (b j) = 1 := by simp [q,b.norm_eq_one]
  rw [hq] at hh
  refine ⟨w,b,hb,j,?_⟩
  rw [changeQ,S.evaluated,hq]
  linarith only [mul_le_mul_of_nonneg_left hh S.pos.le]

theorem caps_all (S : Strain T) (hu : S.μ < 1/40) (hc : DeformedCover T) (i : Ax) :
    S.δ i < 34.4 ∧ S.δ i ≤ 0.432*S.J + 1.3 ∧ S.δ i ≤ 0.184*S.J + 12.5 ∧
    S.δ i ≤ 0.494*S.J - 0.86 := by
  obtain ⟨w,b,hb,j,hj⟩ := S.axis_lower i
  obtain ⟨h₁,h₂,h₃⟩ := hb.table S hu hc j
  refine ⟨S.below i,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ S.pos <;>
    linarith only [hj,h₁,h₂,h₃,S.inv_id]

theorem c14 (S : Strain T) (hu : S.μ < 1/40) (hc : DeformedCover T) (i : Ax) :
    S.δ i ≤ min 34.4 (0.184*S.J + 12.5) :=
  le_min (S.below i).le (S.caps_all hu hc i).2.2.1

theorem c15 (S : Strain T) (ht : traceH T.toLinearMap < 0.735)
    (he : detSmall T) (hc : DeformedCover T) : 56 < S.J := by
  have hu := S.first_cut ht he
  by_contra! hh
  have hb (i : Ax) : S.δ i ≤ 23 := by linarith [(S.caps_all hu hc i).2.2.1]
  have hm := S.second_cut (by linarith) he hb
  linarith only [S.inv_id,mul_le_mul_of_nonneg_left hh S.pos.le,hm]

end Strain

end
end Leech24.Rigidity
