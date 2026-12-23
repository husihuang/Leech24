import Leech24.GridPiece
import Leech24.ForcedMeans

/-!
# Coverage of all values of J and the consequence of a winning estimate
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

def chain (M : Mode) (Y : Band) (i : ℚ) : List Piece → Bool
  | [] => false
  | p :: rest => p.test M Y i && (decide (p.j = 0) || chain M Y p.j rest)

theorem chain.sound (hr : Region S h M) (hv : Y.valid = true)
    (hw : Y.w ≤ 0) (hh : Y.holds h) (hi : (i:ℝ) ≤ S.J)
    {ps : List Piece} (ht : chain M Y i ps = true) : wins S h M := by
  induction ps generalizing i with
  | nil => simp [chain] at ht
  | cons p rest ih =>
    rw [chain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
    rcases ht.2 with he|he
    · exact p.sound ht.1 hr hv hw hh hi (Or.inl he)
    rcases le_total S.J (p.j:ℝ) with hj|hj
    · exact p.sound ht.1 hr hv hw hh hi (Or.inr hj)
    exact ih hj he

theorem no_cover (hr : Region S h M) (hw : wins S h M) :
    ¬ MarginCover S M.eps := by
  intro hc
  obtain ⟨t,hz,ht⟩ := hw
  have hn := all_reached hr.bottom hc M.eps_range.1 M.eps_range.2 t
  unfold Row.reached at hn
  have he := mul_lt_mul_of_pos_right M.small.2 hz
  rw [one_mul] at he
  exact (ht.trans he).not_ge hn

end
end Leech24.SpectrumGrid
