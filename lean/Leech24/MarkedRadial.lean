import Leech24.ThinCount
import Leech24.SelectedWindows
import Leech24.CorrectionSum

/-!
# Radial corrections evaluated on the chosen representatives
-/
namespace Leech24.Radial.Plan
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
variable {p : Plan} {i : ℕ} {l : List ℚ} {g : ℝ}

def item (p : Plan) (x z : ℝ) :=
  (p.k:ℝ)*z + p.transfer x - weightSum |x-8| 1 p.weights * (Window.h (Window.dev x) - 24*z)

theorem item_weight (p : Plan) (x : ℝ) : p.item x (weight x) = p.cost x := rfl

theorem item_zero (h : p.Valid) : p.item 0 0 = 0 := by
  simpa [weight] using (p.item_weight 0).trans (at_zero h)

omit [IsZLattice ℝ L] in
theorem zero_mark {x : Space} (h : Switch.Thin L) (hx : x ∈ L) (hu : 8 ≤ q x) :
    Selection.mark L x = 0 := by
  by_contra hn
  obtain ⟨u,ha,hb,hq⟩ := h hx
  exact hq.not_ge (hu.trans (Selection.minimum hx hn ⟨ha,hb⟩))

omit [IsZLattice ℝ L] in
theorem mark_eq {x : Space} (hm : MinSq (L : Set Space) 4) (ht : Switch.Thin L)
    (hg : Switch.Gap L g) (hp : 0 < g) (hx : x ∈ L) :
    Selection.mark L x = weight (q x) := by
  by_cases hz : x = 0
  · simp [hz,weight]
  have hq := (q_pos hz).ne'
  rcases hg x hx with h|h <;> unfold Switch.δ at h
  · have hd : q x < 8 := by linarith
    simp [Selection.short hm hx hz hd,weight,hq,hd]
  · have hd : 8 < q x := by linarith
    simp [zero_mark ht hx hd.le,weight,hq,hd.ne',not_lt.mpr hd.le]

theorem chosen_sum (hm : MinSq (L : Set Space) 4)
    (hi : i+l.length ≤ 21) (hw : ∀ u ∈ l, 0 ≤ u) :
    ∃ y : ℝ, y ≤ 0 ∧ HasSum (fun v : L => weightSum |q v.val-8| i l * Selection.diff L v.val) y := by
  induction l generalizing i with
  | nil => exact ⟨0,le_rfl,by simp only [weightSum,zero_mul]; exact hasSum_zero⟩
  | cons u l ih =>
    rw [List.length_cons] at hi
    obtain ⟨x,hx,hxs⟩ := Selection.full_windows hm (show i ≤ 20 by omega)
    obtain ⟨y,hy,hys⟩ := ih (i := i+1) (by omega) (fun z hz => hw z (by simp [hz]))
    have hu : 0 ≤ (u:ℝ) := by exact_mod_cast hw u (by simp)
    refine ⟨_,add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx) hy,?_⟩
    simpa only [weightSum,Selection.W,Window.cutoff,cut,add_mul,mul_assoc] using
      (hxs.mul_left (u:ℝ)).add hys

omit [IsZLattice ℝ L] in
theorem chosen_transfer (h : p.Valid) (hm : MinSq (L : Set Space) 4)
    (hc : 0 < p.gap → Switch.Thin L) (hg : Switch.Gap L p.gap) :
    ∃ y : ℝ, 0 ≤ y ∧ HasSum (fun v : L => p.transfer (q v.val)) y := by
  rcases h.nonneg.eq_or_lt with he|hp
  · refine ⟨0,le_rfl,?_⟩
    simp only [transfer,if_pos he.symm]
    exact hasSum_zero
  simp only [transfer,if_neg hp.ne']
  exact Switch.equation8_thin (by simp [Space,Ax]) hm (hc hp) (by exact_mod_cast hp)
    (by norm_num; simpa using (Rat.cast_le (K := ℝ)).mpr h.upper) hg (h.admissible hp)

theorem marked_total (h : p.Valid) (hm : MinSq (L : Set Space) 4)
    (hc : 0 < p.gap → Switch.Thin L) (hg : Switch.Gap L p.gap) :
    ∃ z : ℝ, p.k*33554430 ≤ z ∧ HasSum (fun v : L => p.item (q v.val) (Selection.mark L v.val)) z := by
  obtain ⟨y,hy,hys⟩ := chosen_transfer h hm hc hg
  obtain ⟨x,hx,hxs⟩ := chosen_sum hm (i := 1) (l := p.weights)
    (by have := h.length; omega) h.positive
  have hw := (Selection.full_weight (L := L)).mul_left (p.k:ℝ)
  exact ⟨(p.k:ℝ)*33554430 + y - x,by linarith only [hy,hx],(hw.add hys).sub hxs⟩

end
end Leech24.Radial.Plan
