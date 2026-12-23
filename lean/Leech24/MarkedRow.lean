import Leech24.MarkedLower
import Leech24.MarkedFit
import Leech24.MarkedLow
import Leech24.ThetaEdgeTest

/-!
# The two estimates on the same sum with loss 0.0012
-/
namespace Leech24.Relaxed.Rows
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Intermediate Extraction Radial Auxiliary Cert
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Flexible.Bundle L s} {C : BCode} {n ℓ : ℕ}

structure Situation (e : Flexible.Bundle L s) (n ℓ : ℕ) (C : BCode) : Prop where
  min : MinSq (L : Set Space) 4
  cover : CoversSq (L : Set Space) 2.000001
  book : MarkedBookValid
  chosen : MarkedChoice e n ℓ C
  data : MarkedSource (E L C) (n+ℓ) (rho L)

theorem Situation.atIndex (h : Situation e n ℓ C) {j : ℕ} (hj : n+ℓ = j) :
    MarkedSource (E L C) j (rho L) := hj ▸ h.data

def Solved (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]
    (j : ℕ) (s : ℝ) (b : Table.Row) : Prop :=
  Table.Covers b j (8000*s) → ∃ G : List Tone, Spectrum.Valid G ∧
    b.lower / (100000:ℝ) - 0.0012 ≤ Spectrum.value G L / rho L ∧
    Spectrum.value G L / rho L ≤ b.upper / (100000:ℝ)

theorem combine
    (hall : ∀ b ∈ Table.rows, Solved L (n+ℓ) s b) :
    ∃ S : Table.Row → ℝ,
      (∀ b ∈ Table.rows, Table.Covers b (n+ℓ) (8000*s) → b.lower / (100000:ℝ) - 0.0012 ≤ S b) ∧
      (∀ b ∈ Table.rows, Table.Covers b (n+ℓ) (8000*s) → S b ≤ b.upper / (100000:ℝ)) := by
  have ex (b : Table.Row) : ∃ v : ℝ, b ∈ Table.rows → Table.Covers b (n+ℓ) (8000*s) →
      b.lower / (100000:ℝ) - 0.0012 ≤ v ∧ v ≤ b.upper / (100000:ℝ) := by
    by_cases ht : b ∈ Table.rows ∧ Table.Covers b (n+ℓ) (8000*s)
    · obtain ⟨G,_,hv⟩ := hall b ht.1 ht.2
      exact ⟨Spectrum.value G L / rho L,fun _ _ => hv⟩
    exact ⟨0,fun hb hc => False.elim (ht ⟨hb,hc⟩)⟩
  choose S hs using ex
  exact ⟨S,fun b hb hc => (hs b hb hc).1,fun b hb hc => (hs b hb hc).2⟩

end
end Leech24.Relaxed.Rows
