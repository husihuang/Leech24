import Leech24.FlexibleBox

/-!
# Sign data with a separate allowance for the radius
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

def Signs (f : Ax → Space) (t : Ax → ℝ) (s : ℝ) :=
  ∀ ε : Ax → ℝ, (∀ i, |ε i| = 1) →
    ∃ p : Space, q p ≤ room s ∧ ∀ i, 2*⟪p,f i⟫ = ε i * (t i+s)

theorem bounded_signs (a : Diagonal t s) (h : ∀ y ∈ Box f t s, q y ≤ room s) : Signs f t s := by
  have hi : Function.Injective (tests f) := by
    intro x y he
    by_contra hn
    have hm : ‖x-y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)
    have hb : ‖x-y‖⁻¹ • (x-y) ∈ Box f t s := by
      intro i
      have hu : ⟪x,f i⟫ = ⟪y,f i⟫ := congrArg (fun v : Space => v i) he
      rw [real_inner_smul_left,inner_sub_left,hu,sub_self,mul_zero,abs_zero,mul_zero]
      exact a.width i
    have ht := h _ hb
    simp [q,norm_smul,hm] at ht
    unfold room at ht
    linarith [a.small]
  intro ε hε
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hi
    (WithLp.toLp 2 (fun i => ε i*(t i+s)/2))
  have he (i : Ax) : 2*⟪v,f i⟫ = ε i*(t i+s) := by
    have hh : ⟪v,f i⟫ = ε i*(t i+s)/2 := congrArg (fun x : Space => x i) hv
    linarith
  refine ⟨v,h v ?_,he⟩
  intro i
  have hh := congrArg abs (he i)
  rw [abs_mul,abs_of_nonneg zero_le_two,abs_mul,hε,one_mul,abs_of_nonneg (a.width i)] at hh
  exact hh.le

structure Prepared (f : Ax → Space) (t : Ax → ℝ) (s : ℝ) : Prop where
  pos : 0 ≤ s
  small : s ≤ 1/100
  first : t 0 = -s
  lower : ∀ i, i ≠ 0 → s ≤ t i
  upper : ∀ i, t i ≤ 0.210014
  floor : 1/100000 ≤ s
  norm : ∀ i, q (f i) = 1+t i
  pair : ∀ i j, i ≠ j → 2*|⟪f i,f j⟫| ≤ t i+t j
  signs : Signs f t s

theorem Selected.prepared {L : Submodule ℤ Space} [DiscreteTopology L]
    {w : Space} {b : Ax → Space} (h : Selected L w s b) (hs : 1/100000 ≤ s) :
    Prepared (φ w ∘ b) (tilt w ∘ b) s :=
  ⟨h.gap.pos.le,h.gap.small,h.cols.first,h.cols.lower,h.cols.upper,hs,
    h.cols.norm,h.cols.pair,bounded_signs h.cols.toDiagonal (fun _ => h.bounds)⟩


theorem prepare {L : Submodule ℤ Space} [DiscreteTopology L] {w : Space}
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hw : w ∈ L) (he : q w = 8*(1-s)) (hs : 1/100000 ≤ s) (hu : s ≤ 1/100) :
    ∃ f t, Prepared f t s ∧ Sourced L f := by
  obtain ⟨b,hb⟩ := Gap.chosen ⟨hm,hc,hw,he,by linarith,hu⟩
  exact ⟨_,_,hb.prepared hs,hb.source⟩

end
end Leech24.Extraction.Flexible
