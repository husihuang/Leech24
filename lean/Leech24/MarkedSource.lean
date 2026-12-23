import Leech24.MarkedShort
import Leech24.ThetaEdge
import Leech24.ThetaSource

/-!
# Mass of selected representatives on the common lattice
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

variable {D : Submodule ℤ Space} [DiscreteTopology D] [IsZLattice ℝ D]
  {j : ℕ} {ρ : ℝ} {R : Recipe}

open Short

structure MarkedSource (D : Submodule ℤ Space) [DiscreteTopology D] [IsZLattice ℝ D]
    (j : ℕ) (ρ : ℝ) : Prop where
  min : MinSq (D : Set Space) 4
  dual : ∀ y ∈ recip D, y ≠ 0 → 64/100 ≤ q y
  index : rho D = ρ/2^j
  pos : 85/100 < ρ
  classes : ∃ m : D → ℝ, HasSum m (mass j:ℝ) ∧ m 0 = 0 ∧
    ∀ v : D, v ≠ 0 → Allowed (q v.val) (m v)
  short : ∃ N : ℝ, N ≤ (limit j:ℝ) ∧ HasSum (fun v : D => shortWeight (q v.val)) N

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Flexible.Bundle L s} {C : BCode} {d ℓ : ℕ}

theorem marked_source (h : MarkedChoice e d ℓ C) (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hr : 85/100 < rho L) : MarkedSource (E L C) (d+ℓ) (rho L) := by
  refine ⟨fun x hx hn => hm x (Choice.sub L C hx) hn,fun y hy hn => ?_,?_,hr,?_,?_⟩
  · exact (MarkedChoice.dual_min L C hm hc (recip_iff.mp hy) hn).le
  · rw [rho,h.volume,rho,mul_inv_rev,div_eq_mul_inv]
  · rw [mass_cast]
    exact ⟨fun v => Selection.mark L v.val,h.equation23,Selection.zero L,
      fun v hn => Allowed.of_mark hm hc (Choice.sub L C v.property)
        (fun hz => hn (Subtype.ext hz))⟩
  obtain ⟨_,hn,hs⟩ := h.equation27 hm
  rw [limit_cast]
  exact ⟨_,hn,hs⟩

end
end Leech24.Auxiliary
