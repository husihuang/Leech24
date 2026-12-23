import Leech24.MarkedRadial
import Leech24.RelaxedDensity

/-!
# Seven density comparisons at positive gaps
-/
namespace Leech24.Radial.Plan
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Cert Laguerre Intermediate Extraction
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
variable {p : Plan} {A : PairData} {R : ℚ}

theorem thin_sum (h : p.Valid) (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2.000001) (hg : Switch.Gap L p.gap)
    (hk : 0.000004 < (p.gap:ℝ)) :
    ∃ z : ℝ, p.k*33554430 ≤ z ∧ HasSum (fun v : L => p.cost (q v.val)) z := by
  have ht : Switch.Thin L := @Switch.thin_of_gap _ _ _ _ _ hc hk hg
  obtain ⟨z,hz,hs⟩ := marked_total h hm (fun _ => ht) hg
  exact ⟨z,hz,hs.congr_fun fun v => by rw [mark_eq hm ht hg (by linarith) v.property,item_weight]⟩

theorem Row.thin_aggregate (h : p.Row A R) (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2.000001) (hg : Switch.Gap L p.gap)
    (hk : 0.000004 < (p.gap:ℝ)) :
    (∑' v : L, phi A.primal (q v.val)) + (p.k:ℝ)*33554430 ≤ A.P 0 := by
  obtain ⟨y,hy,hys⟩ := thin_sum h.valid hm hc hg hk
  have hs : Summable (fun v : L => phi A.primal (q v.val)) := by
    simpa using phi_sum L A.primal one_pos
  have ht : HasSum (fun v : L => if v = 0 then A.P 0 else 0) (A.P 0) := hasSum_ite_eq _ _
  apply le_trans (add_le_add le_rfl hy)
  apply hasSum_le _ (hs.hasSum.add hys) ht
  intro v
  split
  next h₀ => subst v; simp [at_zero h.valid,h.pair.toValid.left0]
  next h₀ =>
    exact h.point (hm _ v.property (fun he => h₀ (Subtype.ext he))) (hg _ v.property)

theorem Row.thin_density (h : p.Row A R) (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2.000001) (hg : Switch.Gap L p.gap)
    (hk : 0.000004 < (p.gap:ℝ)) :
    rho L < (R:ℝ) := by
  have hs : 0 < A.dual.eval 0 := by rw [h.pair.toValid.right0]; exact h.positive
  have hi := A.paired.near_density L hm hc
    (fun x hx => h.pair.lower x (by norm_num at hx ⊢; exact hx)) hs.le
  rw [h.pair.toValid.right0] at hi
  apply lt_of_mul_lt_mul_right _ h.positive.le
  linarith only [h.thin_aggregate hm hc hg hk,hi,h.limit]

end
end Leech24.Radial.Plan
