import Leech24.ThetaTransport

/-!
# Exact rational values from Tables 3 and 4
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

def seedBook : List (ℕ × Seed) :=
  [(10,⟨183/100,1580/10000⟩),
   (10,⟨211/100,620/10000⟩),
   (12,⟨160/100,4340/10000⟩),
   (14,⟨160/100,2750/10000⟩),
   (16,⟨160/100,2540/10000⟩),
   (18,⟨127/100,6379/10000⟩),
   (18,⟨133/100,5327/10000⟩),
   (18,⟨138/100,4722/10000⟩),
   (18,⟨142/100,4362/10000⟩),
   (18,⟨146/100,4081/10000⟩),
   (18,⟨150/100,3862/10000⟩),
   (18,⟨154/100,3688/10000⟩),
   (18,⟨158/100,3551/10000⟩)]

def BookValid : Prop := ∀ p ∈ seedBook, Seed.Valid p.1 p.2

theorem BookValid.lookup (h : BookValid) {s : Seed} (hm : (j,s) ∈ seedBook) : s.Valid j :=
  h _ hm

end
end Leech24.Auxiliary
