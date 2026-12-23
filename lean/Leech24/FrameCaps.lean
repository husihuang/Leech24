import Leech24.VarianceRow

/-!
# All rational endpoints in Table 2 and the centered Frobenius bound
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {r d U T : ℝ}

theorem Prepared.cap {B : ℝ} (a : Prepared f t s)
    (hd : s ≤ d) (hd' : d ≤ 1/100) (hu : 0 < U) (hu' : U ≤ 1)
    (he : 4*d*(23+U+d) < (U+24*d)^2) (hb : 54*d ≤ B)
    (h₁ : envelope d U (1/2) (20*d) ≤ B) (h₂ : envelope d U (1/2) U ≤ B) :
    tr t < U ∧ frobSq (synth f) ≤ B := by
  have hv := a.trace_cap hd hd' hu hu' he
  refine ⟨hv,a.frob.trans ?_⟩
  unfold costBound
  linarith only [a.row hd hd' hv.le (by norm_num) le_rfl hb h₁ h₂]

theorem Prepared.cap_11 (a : Prepared f t s) (hs : 8*s ≤ 11/1000) :
    tr t < 326/1000 ∧ frobSq (synth f) ≤ 119/1000 := by
  apply a.cap (d := 11/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound]

theorem Prepared.cap_19 (a : Prepared f t s) (hs : 8*s ≤ 19/1000) :
    tr t < 415/1000 ∧ frobSq (synth f) ≤ 179/1000 := by
  apply a.cap (d := 19/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound]

theorem Prepared.cap_30 (a : Prepared f t s) (hs : 8*s ≤ 30/1000) :
    tr t < 504/1000 ∧ frobSq (synth f) ≤ 264/1000 := by
  apply a.cap (d := 30/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound]

theorem Prepared.cap_42 (a : Prepared f t s) (hs : 8*s ≤ 42/1000) :
    tr t < 578/1000 ∧ frobSq (synth f) ≤ 347/1000 := by
  apply a.cap (d := 42/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound]

theorem Prepared.cap_45 (a : Prepared f t s) (hs : 8*s ≤ 45/1000) :
    tr t < 594/1000 ∧ frobSq (synth f) ≤ 368/1000 := by
  apply a.cap (d := 45/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound]

theorem Prepared.cap_56 (a : Prepared f t s) (hs : 8*s ≤ 56/1000) :
    tr t < 646/1000 ∧ frobSq (synth f) ≤ 433/1000 := by
  apply a.cap (d := 56/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound]

theorem Prepared.cap_58 (a : Prepared f t s) (hs : 8*s ≤ 58/1000) :
    tr t < 655/1000 ∧ frobSq (synth f) ≤ 446/1000 := by
  apply a.cap (d := 58/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound]

theorem Prepared.cap_80 (a : Prepared f t s) (hs : 8*s ≤ 80/1000) :
    tr t < 735/1000 ∧ frobSq (synth f) ≤ 562/1000 := by
  apply a.cap (d := 80/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound]

theorem Prepared.cap_30_coarse (a : Prepared f t s) (hs : 8*s ≤ 30/1000) :
    tr t < 504/1000 ∧ frobSq (synth f) ≤ 265/1000 :=
  ⟨(a.cap_30 hs).1,(a.cap_30 hs).2.trans (by norm_num)⟩

theorem Prepared.spread (a : Prepared f t s) : q (traceFree (synth f)) ≤ 546/1000 := by
  have ht : 12*sqs t + 11/24*(tr t)^2 ≤ 546/1000 := by
    apply a.row a.small le_rfl a.trace_global.le le_rfl <;> norm_num [envelope,varianceBound]
  rw [traceFree_norm,a.traceH]
  have hh := a.frob
  unfold costBound at hh
  linarith only [ht,hh]

end
end Leech24.Extraction
