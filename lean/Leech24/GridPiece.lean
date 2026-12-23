import Leech24.GridTargets

/-!
# An exact certificate for one spectral rectangle, with an unbounded last column
-/
namespace Leech24.SpectrumGrid
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Rigidity Cycles Symmetry Finset
variable {T : Space ≃L[ℝ] Space} {S : Strain T}
variable {d : Ax → ℝ} {h ε A K V U B C J : ℝ}

variable {P : Row} {Y : Band} {a k x y z i j ε₀ ρ : ℚ}
variable {M : Mode}

structure Piece where
  j : ℚ
  pick : Choice
  how : Method

def Piece.test (p : Piece) (M : Mode) (Y : Band) (i : ℚ) : Bool :=
  let row := price p.pick
  let k := high Y.r p.j M.eps
  let slope := p.how.slope Y (1+Y.r)
  let z := denom row i Y.r M.eps
  decide (0 ≤ k ∧ 0 < z) &&
    quick row Y (1+Y.r) k slope.1 slope.2 (M.ratio*z)

structure Region (S : Strain T) (h : ℝ) (M : Mode) : Prop where
  bottom : Bottom S.δ h
  start : (M.start:ℝ) ≤ S.J
  upper : ∀ i, S.δ i ≤ stretchBound S.J h (12*M.eps)

def wins (S : Strain T) (h : ℝ) (M : Mode) : Prop :=
  ∃ t : Choice, let P := price t
                let z := marginTarget P.n S.J h P.L P.m M.eps
                0 < z ∧ P.real.value S.δ < M.ratio*z

theorem Piece.sound (p : Piece) (ht : p.test M Y i = true) (hr : Region S h M)
    (hv : Y.valid = true) (hw : Y.w ≤ 0) (hh : Y.holds h)
    (hi : (i:ℝ) ≤ S.J) (hj : p.j = 0 ∨ S.J ≤ (p.j:ℝ)) :
    wins S h M := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hk,hz⟩,ht⟩ := ht
  have ha : 0 ≤ ((1+Y.r:ℚ):ℝ) := by
    push_cast; linarith only [hr.bottom.nonneg,hh.2]
  have hb : SectionBounds S.δ ((1+Y.r:ℚ):ℝ) (high Y.r p.j M.eps) := by
    refine ⟨S.sum_zero,S.bounded,ha,by exact_mod_cast hk,fun t => ?_,fun t => ?_⟩
    · push_cast; linarith only [hr.bottom.lower t,hh.2]
    exact (hr.upper t).trans (cap_le hh.2 hj)
  have hg := Y.eq_C11 hv hr.bottom hh S.nonnegative S.sum_zero
  have hu := var_limit hb hw hv hg
  have hp := quick.bound ht hb hu (slope_bound p.how S.nonnegative hb hg)
  have hd := denom_le (ε₀ := M.eps) (price_pos p.pick) hi hh.2
  have hz' : 0 < (denom (price p.pick) i Y.r M.eps:ℝ) := by exact_mod_cast hz
  rw [Rat.cast_mul] at hp
  exact ⟨p.pick,hz'.trans_le hd,hp.trans_le
    (mul_le_mul_of_nonneg_left hd M.small.1.le)⟩

end
end Leech24.SpectrumGrid
