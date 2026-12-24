import Leech24.FrameLemma
import Leech24.FrobeniusBounds

/-!
# The entry, support and strict spectral bounds of Section 3
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s : ℝ} {t : Ax → ℝ} {f : Ax → Space}

theorem Prepared.equation12 (a : Prepared f t s) :
    t 0 = -s ∧ (∀ i, i ≠ 0 → s ≤ t i ∧ t i < 185/1000) ∧
    (∀ i j, i ≠ j → 2*|⟪f i,f j⟫| ≤ t i+t j) ∧
    ∀ x, (1/2-s)*q x ≤ q (synth f x) :=
  ⟨a.first,fun i h => ⟨a.lower i h,a.tight i⟩,a.pair,a.spectral⟩

theorem Prepared.equation13 (a : Prepared f t s) :
    (∑ i : Fin 23, (t i.succ-s)^2) ≤ 4*s := by
  have he (i : Fin 23) : (t i.succ-s)^2 = (tail t i)^2 - (2*s)*tail t i + s^2 := by
    unfold tail
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,a.sqs_eq,a.trace_eq]
  push_cast
  linarith only [a.small_moment,sq_nonneg s]

theorem Prepared.equation15 (a : Prepared f t s) (ε : Fin 23 → ℝ) (he : ∀ i, |ε i| = 1) :
    ∃ p : Space, ⟪p,f 0⟫ = 0 ∧
      (∀ i : Fin 23, 2*⟪p,f i.succ⟫ = ε i*(t i.succ+s)) ∧ q p ≤ s := by
  let e : Ax → ℝ := Fin.cases 1 ε
  have h (i : Ax) : |e i| = 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact abs_one
    exact he j
  obtain ⟨p,hp,hq⟩ := a.signs e h
  refine ⟨p,?_,fun i => hq i.succ,hp⟩
  have := hq 0
  rw [a.first,neg_add_cancel,mul_zero] at this
  linarith

theorem Prepared.equation18 (a : Prepared f t s) :
    frobSq (synth f) - (tr t)^2/24 < 546/1000 ∧
    ‖err (synth f)‖ < 3/4 ∧
    ∀ x, 49/100*q x ≤ q (synth f x) ∧ q (synth f x) ≤ 7/4*q x := by
  have hb := (a.cap_80 (by linarith only [a.small])).2
  have hs : 12*sqs t + 11/24*(tr t)^2 ≤ 54/100 := by
    apply a.row a.small le_rfl a.trace_global.le le_rfl <;> norm_num [envelope,varianceBound]
  refine ⟨?_,?_,fun x => ⟨?_,frob_upper (by linarith only [hb]) x⟩⟩
  · have hh := a.frob
    unfold costBound at hh
    linarith only [hh,hs]
  · unfold frobSq q at hb
    nlinarith only [hb,norm_nonneg (err (synth f))]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [a.small]) (q_nonneg x))
    (a.spectral x)

end
end Leech24.Extraction
