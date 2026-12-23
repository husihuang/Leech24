import Leech24.LowBound
import Leech24.FittedProduct
import Leech24.VerifiedDensity

/-!
# Pairs of bounds on the same Gaussian sum
-/
namespace Leech24.Rows
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Intermediate Extraction Radial Auxiliary Cert
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Decomposition L s} {C : BCode} {n ℓ : ℕ}

structure Situation (e : Decomposition L s) (n ℓ : ℕ) (C : BCode) : Prop where
  min : MinSq (L : Set Space) 4
  cover : CoversSq (L : Set Space) 2
  angle : AngleBound L
  book : BookValid
  chosen : Choice e n ℓ C
  data : Source (E L C) (n+ℓ) (rho L)

theorem Situation.atIndex (h : Situation e n ℓ C) {j : ℕ} (hj : n+ℓ = j) :
    Source (E L C) j (rho L) := hj ▸ h.data

def Solved (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]
    (j : ℕ) (s : ℝ) (b : Table.Row) : Prop :=
  Table.Covers b j (8000*s) → ∃ G : List Tone, Spectrum.Valid G ∧
    b.lower / (100000:ℝ) ≤ Spectrum.value G L / rho L ∧
    Spectrum.value G L / rho L ≤ b.upper / (100000:ℝ)

theorem combine
    (hall : ∀ b ∈ Table.rows, Solved L (n+ℓ) s b) :
    ∃ S : Table.Row → ℝ,
      (∀ b ∈ Table.rows, Table.Covers b (n+ℓ) (8000*s) → b.lower / (100000:ℝ) ≤ S b) ∧
      (∀ b ∈ Table.rows, Table.Covers b (n+ℓ) (8000*s) → S b ≤ b.upper / (100000:ℝ)) := by
  have ex (b : Table.Row) : ∃ v : ℝ, b ∈ Table.rows → Table.Covers b (n+ℓ) (8000*s) →
      b.lower / (100000:ℝ) ≤ v ∧ v ≤ b.upper / (100000:ℝ) := by
    by_cases ht : b ∈ Table.rows ∧ Table.Covers b (n+ℓ) (8000*s)
    · obtain ⟨G,_,hv⟩ := hall b ht.1 ht.2
      exact ⟨Spectrum.value G L / rho L,fun _ _ => hv⟩
    exact ⟨0,fun hb hc => False.elim (ht ⟨hb,hc⟩)⟩
  choose S hs using ex
  exact ⟨S,fun b hb hc => (hs b hb hc).1,fun b hb hc => (hs b hb hc).2⟩

end
end Leech24.Rows
