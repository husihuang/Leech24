import Leech24.SignedNumbers

/-!
# Verification of all near and far conditions in the signed counterexamples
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
  {slackMin actualAllowed priceDist : ℝ}

structure SignedTest (P : Space ≃L[ℝ] Space) (S : Strain P)
    (W : Witness r n) (x : Space) (j : Fin r → Fin n)
    (s w b d : ℝ) : Prop where
  target : Level W.hole x 1
  positions : Matches W.hole x j
  centered : ∀ a, ∑ i, row j a i = 0
  has_neg : ∀ a, row j a (j a) < 0
  means : Hole.cost (row j) = 0
  normalized : Normalized (adjusted j)
  price : Hole.cost (adjusted j) = w
  allowed : Hole.budget n S.μ (12/11) = b
  fails : 0 < b ∧ b < w
  positive : 0 < s
  margin : ∀ a i, s ≤ loss S W.hole a i - lap (row j a) i
  exact_margin : ∃ a i, s = loss S W.hole a i - lap (row j a) i
  at_zero : ∀ a i, 0 < loss S W.hole a i
  response : ∀ y, 2*⟪P y,P (preimage n x)⟫ = S.μ*W.hole.response (row j) y
  nearest : ∀ a i, 2 < distanceSq P (P (preimage n x)) (W.hole.y a i)
  outer : distanceSq P (P (preimage n x)) x = d
  enters : d < 2

theorem check_signed (h : ExampleMap P) (S : Strain P) (hf : Family r n)
    (hd : Exact W z j m) (hx : Level W.hole (relative n W.centerNum z) 1)
    (hm : 0 < m) (hs : 0 < correction n)
    (hw : 0 < Hole.budget n (1/80) (12/11) ∧
      Hole.budget n (1/80) (12/11) < (r:ℝ)*correction n)
    (he : distanceSq P (P (preimage n (relative n W.centerNum z)))
      (relative n W.centerNum z) = priceDist) (hlt : priceDist < 2) :
    SignedTest P S W (relative n W.centerNum z) j (m/(44*(n:ℝ)^2)) ((r:ℝ)*correction n)
      (Hole.budget n (1/80) (12/11)) priceDist := by
  let x := relative n W.centerNum z
  have hp := len_pos n
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hg : IsGram W.hole.y := W.metric
  have hl : 0 < (m:ℝ)/(44*(n:ℝ)^2) := by positivity
  have hb (a i) : (m:ℝ)/(44*(n:ℝ)^2) ≤ loss S W.hole a i - lap (row j a) i := by
    rw [h.slack_eq S hf]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hd.2.1 a i
  have hr (y) : 2*⟪P y,P (preimage n x)⟫ = S.μ*W.hole.response (row j) y := by
    rw [h.displacement,response hf hg hd.matches,h.mu S,scale]
    ring
  refine ⟨hx,hd.matches,vanishes hf j,?_,no_cost hf j,normalized j,actual_cost hf j,
    by rw [h.mu S],hw,hl,hb,?_,?_,hr,?_,he,hlt⟩
  · intro a
    have hv : row j a (j a) + correction n = 0 := by
      change adjusted j a (j a) = 0
      simp [formula]
    linarith only [hv,hs]
  · obtain ⟨a,i,hi⟩ := hd.2.2.1
    exact ⟨a,i,by rw [h.slack_eq S hf,hi]⟩
  · intro a i
    have hv : (offsetSq W (W.sites a i):ℝ) < 8*(n:ℝ)^2 := by exact_mod_cast hd.2.2.2 a i
    rw [h.loss_eq,sub_pos,div_lt_iff₀ (by positivity)]
    linarith only [hv]
  intro a i
  change 2 < distanceSq P (P (preimage n x)) _
  rw [distanceSq,q_sub,hr,response_lap hg,loss_formula S W.hole]
  linarith only [q_nonneg (P (preimage n x)),mul_pos S.pos (hl.trans_le (hb a i))]

end
end Leech24.SignedWeights
