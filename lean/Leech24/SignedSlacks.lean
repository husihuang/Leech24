import Leech24.GreenWeights

/-!
# Binding the rational slacks in Table C2 to the ordered hole data
-/
namespace Leech24.SignedWeights
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

open Intrusion Frame.Shell
variable {S : Strain P} {j : Fin r → Fin n} {a : Fin r} {i : Fin n}

variable {W : Witness r n} {z : ZVec} {m : ℤ}

def offsetSq (W : Witness r n) (v : ZVec) :=
  (Cycles.offset n W.centerNum v 2)^2

def comparison (W : Witness r n) (z : ZVec) (a : Fin r) (i : Fin n) :=
  dot (Cycles.offset n W.centerNum z) (Cycles.offset n W.centerNum (W.sites a i))

def slack (W : Witness r n) (j : Fin r → Fin n) (a : Fin r) (i : Fin n) :=
  19*(n:ℤ)^2 - 12*offsetSq W (W.sites a i) +
    77*(n:ℤ)^3 * if i=j a then 1 else 0

def Exact (W : Witness r n) (z : ZVec) (j : Fin r → Fin n) (m : ℤ) : Prop :=
  (∀ a i, comparison W z a i =
    8*(n:ℤ)-8*(n:ℤ)^2*(if i=j a then 1 else 0)) ∧
  (∀ a i, m ≤ slack W j a i) ∧ (∃ a i, m = slack W j a i) ∧
  ∀ a i, offsetSq W (W.sites a i) < 8*(n:ℤ)^2

instance (W : Witness r n) (z : ZVec) (j : Fin r → Fin n) (m : ℤ) :
    Decidable (Exact W z j m) := by unfold Exact; infer_instance

omit [NeZero r] in
theorem Exact.matches (hh : Exact W z j m) :
    Matches W.hole (relative n W.centerNum z) j := by
  intro a i
  change ⟪relative n W.centerNum z,relative n W.centerNum (W.sites a i)⟫ = _
  have he := hh.1 a i
  unfold comparison at he
  rw [relative_inner,he]
  have hn := (len_pos n).ne'
  split <;> push_cast <;> field_simp

omit [NeZero r] in
theorem offset_sq (W : Witness r n) (v : ZVec) :
    (relative n W.centerNum v 2)^2 = (offsetSq W v:ℝ) / (8*n^2) := by
  rw [coordinate_square,offsetSq,Int.cast_pow]

theorem ExampleMap.mu (h : ExampleMap P) (S : Strain P) : S.μ = 1/80 := by
  linarith only [S.trace,h.trace]

omit [NeZero r] in
theorem ExampleMap.loss_eq (h : ExampleMap P) (S : Strain P)
    (W : Witness r n) (a : Fin r) (i : Fin n) :
    loss S W.hole a i = 24/11 - 3*(offsetSq W (W.sites a i):ℝ)/(11*n^2) := by
  have he := loss_formula S W.hole a i
  rw [h.eval,W.hole.radius,h.mu S,show W.hole.y a i =
    relative n W.centerNum (W.sites a i) from rfl,offset_sq] at he
  simp only [div_eq_mul_inv,mul_inv] at he ⊢
  linarith only [he]

theorem ExampleMap.slack_eq (h : ExampleMap P) (S : Strain P) (hf : Family r n)
    (W : Witness r n) (j : Fin r → Fin n) (a : Fin r) (i : Fin n) :
    loss S W.hole a i - lap (row j a) i = (slack W j a i : ℝ)/(44*n^2) := by
  have hn := (len_pos n).ne'
  rw [h.loss_eq,lap_eq hf,slack]
  push_cast
  split <;> field_simp <;> ring

end
end Leech24.SignedWeights
