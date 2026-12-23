import Leech24.CycleHole
import Leech24.ChargeChoice

/-!
# Strict cycle inequalities force an empty ball in the deformed lattice
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {a b : Fin r} {y : Fin r → Fin n → Space}

open Rigidity
variable {T : Space ≃L[ℝ] Space} {S : Strain T} {A : Hole Standard.Λ (Fin r) (Fin n)}

def loss (S : Strain T) (A : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) (i : Fin n) :=
  2 + quad S.basis S.δ (A.y a i)

omit [NeZero n] in
theorem loss_formula (S : Strain T) (A : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) (i : Fin n) :
    q (T (A.y a i)) = 2 + S.μ*loss S A a i := by
  rw [S.evaluated,A.radius,loss]

omit [NeZero n] in
theorem loss_lower (S : Strain T) (A : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) (i : Fin n) :
    -4.6 ≤ loss S A a i := by
  have he := S.uniform_lower (A.y a i)
  rw [loss_formula S A,A.radius] at he
  apply le_of_mul_le_mul_left _ S.pos
  linarith only [he]

theorem response_lap (h : IsGram A.y) (w : Fin r → Fin n → ℝ) (a : Fin r) (i : Fin n) :
    A.response w (A.y a i) = lap (w a) i := by
  rw [Hole.response,← gram_apply w a i]
  refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  rw [h a i b j,mul_comm]

theorem cycle_shift [NeZero r] (h : IsGram A.y) (S : Strain T)
    {w : Fin r → Fin n → ℝ} (hn : ∀ a i, 0 ≤ w a i)
    (hc : Hole.cost w < 2/n*(S.J - ((n:ℝ)+1)*2.3))
    (hs : ∀ a i, lap (w a) i < loss S A a i) : ¬ DeformedCover T := by
  have ht := A.empty_ball T (μ := S.μ) (h := 2.3) (ε := 0) standard_min standard_even
    S.pos (by norm_num) le_rfl S.uniform_lower hn (by
      simpa only [Hole.budget,Fintype.card_fin,Strain.J,sub_zero] using hc) (by
      intro a i
      rw [response_lap h,loss_formula S A,zero_mul,add_zero]
      exact add_lt_add_left (mul_lt_mul_of_pos_left (hs a i) S.pos) _)
  simpa only [DeformedCover,zero_mul,add_zero] using ht

end
end Leech24.Cycles
