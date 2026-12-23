import Leech24.MeanWindow

/-!
# The relaxed displacement criterion (F2) for any certified cycle charge
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset Rigidity
variable {r n : ℕ} [NeZero n] {i j k : Fin n}
  {g f p d w : Fin n → ℝ} {B ε m : ℝ}
  {v : Turn n} {M : Mask n} {F : Form} {z : Fin n → ℤ} {X : Atlas n}
  {T : Space ≃L[ℝ] Space} {S : Strain T} {A : Hole Standard.Λ (Fin r) (Fin n)}

def MarginCover (S : Strain T) (ε : ℝ) :=
  CoversSq (T '' (Standard.Λ : Set Space)) (2 + ε*S.μ)

def marginTarget (n : ℕ) (J h L m ε : ℝ) :=
  min (L - m*ε) (2/n*(J - ((n:ℝ)+1)*h) - 11*ε)

theorem Checked.eq_F2 [NeZero r] (h : Checked X F) (hr : RayLimit r X)
    (hm : Slack n F m) (hg : IsGram A.y) (he : 0 ≤ ε) (hu : ε ≤ 1/20)
    {c : ℝ} (hp : 0 ≤ c) (hP : ∀ x, (1-c*S.μ)*q x ≤ q (T x))
    (ht : totalCharge F S A < marginTarget n S.J c F.level m ε) :
    ¬ MarginCover S ε := by
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  have ha (a : Fin r) : F.score (loss S A a) < F.level - m*ε := by
    apply lt_of_le_of_lt _ ht₁
    exact single_le_sum (f := fun j => F.score (loss S A j))
      (fun j _ => (h.positive (loss_lower S A j)).le) (mem_univ a)
  have hv (a) : ε < mean (loss S A a) :=
    lt_of_not_ge fun hd => (ha a).asymm (hm.loss (loss_lower S A a) he hu hd)
  have hs (a) := h.relax hr (loss_lower S A a) (hv a) he
  unfold StrictSolution at hs
  choose w hw hq hsum using hs
  apply A.empty_ball T standard_min standard_even S.pos hp he hP hw
  · have hh : (∑ a, (∑ i, w a i)/(n:ℝ)) <
        ∑ a, (F.score (loss S A a) + 10/r*ε) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro a _
      rw [div_lt_iff₀ (len_pos n),mul_comm]
      exact hsum a
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc (r:ℝ),mul_div_cancel₀ _ (len_pos r).ne'] at hh
    rw [Hole.cost,Hole.budget,Fintype.card_fin]
    unfold totalCharge Strain.J at ht₂
    linarith only [hh,ht₂]
  intro a i
  rw [response_lap hg,loss_formula S A]
  linarith only [mul_lt_mul_of_pos_left (hq a i) S.pos]

end
end Leech24.Cycles
