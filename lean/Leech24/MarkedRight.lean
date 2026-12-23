import Leech24.WeightedSum
import Leech24.ThinDensity

/-!
# The right-hand comparison for a selected vector of squared length at least eight
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

variable {G : List Tone} {p : Plan} {A : PairData} {w : ℕ} {c : ℚ}

open Frame Extraction Angle Laguerre Spectrum
open Real (pi exp exp_pos exp_zero)
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

namespace Plan

def EitherGap (p : Plan) : Prop :=
  (p.gap = 0 ∧ p.k + 24*p.weights.sum ≤ 0) ∨ 4/1000000 < p.gap

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem EitherGap.thin (h : EitherGap p) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L p.gap) (hp : 0 < p.gap) : Switch.Thin L := by
  have hh : 4/1000000 < p.gap := h.resolve_left (fun hs => hp.ne' hs.1)
  have ht := (Rat.cast_lt (K := ℝ)).mpr hh
  norm_num at ht
  exact @Switch.thin_of_gap _ _ _ _ _ hc (by linarith only [ht]) hg

theorem weightSum_bound (x : ℝ) (i : ℕ) (l : List ℚ) (h : ∀ u ∈ l, 0 ≤ u) :
    weightSum x i l ≤ (l.sum:ℝ) := by
  induction l generalizing i with
  | nil => simp [weightSum]
  | cons u l ih =>
    have hu : 0 ≤ (u:ℝ) := by exact_mod_cast h u (by simp)
    rw [weightSum,List.sum_cons,Rat.cast_add]
    exact add_le_add (mul_le_of_le_one_right hu (min_le_left _ _))
      (ih (i+1) (fun w hw => h w (by simp [hw])))

theorem item_right (h : p.Valid) (hz : p.gap = 0) (hk : p.k + 24*p.weights.sum ≤ 0)
    (hx : 8 ≤ x) {z : ℝ} (hn : 0 ≤ z) :
    p.item x z ≤ p.side false (x-8) := by
  have hw := weightSum_bound (x-8) 1 _ h.positive
  have hm : (p.k:ℝ) + 24*(p.weights.sum:ℝ) ≤ 0 := by exact_mod_cast hk
  have ht := mul_nonpos_of_nonpos_of_nonneg
    (show (p.k:ℝ) + 24*weightSum (x-8) 1 p.weights ≤ 0 by linarith only [hw,hm]) hn
  have he : axis false (x-8) = x := by simp [axis]
  rw [item,side,he,abs_of_nonneg (sub_nonneg.mpr hx),transfer,Transfer.eval,
    if_pos hz,if_pos hz,show height false = 0 by rfl]
  linarith only [ht]

end Plan

theorem WindowFit.marked_right (h : WindowFit p A G c) (hz : p.gap = 0)
    (hk : p.k + 24*p.weights.sum ≤ 0) (hl : 8 ≤ x) (hu : x ≤ 48)
    {z : ℝ} (hn : 0 ≤ z) :
    phi A.primal x + p.item x z + (c:ℝ)*Lifted.trimmed x ≤ gstar G x := by
  have he := h.right (x-8) (by rw [hz,Rat.cast_zero]; linarith) (by linarith)
  have ha : axis false (x-8) = x := by simp [axis]
  rw [Band.Weighted,Band.edgeSide,if_neg (by decide),ha] at he
  rw [h.pair.toValid.phi,Lifted.trimmed,if_neg (not_lt.mpr hl),mul_zero]
  exact le_trans (add_le_add (add_le_add le_rfl (Plan.item_right h.valid hz hk hl hn)) le_rfl) he

end
end Leech24.Radial
