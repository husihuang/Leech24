import Leech24.EdgeTangentBound

/-!
# All three rounded tangents in Table 5
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

open Frame Extraction Angle Real
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

namespace Slope

def first : Slope := ⟨871/1000,11083677772552/10^14,66356269/10^7,70097260/10^7⟩
def second : Slope := ⟨872/1000,11198422478200/10^14,66152371/10^7,69863299/10^7⟩
def third : Slope := ⟨881/1000,12225242680920/10^14,64344608/10^7,67800753/10^7⟩

set_option maxRecDepth 16000 in
theorem verified : first.test = true ∧ second.test = true ∧ third.test = true := by
  decide +kernel

theorem bound {m : Slope} (ht : m.test = true) (ha : AngleBound L) :
    (m.alpha:ℝ) - m.beta*rho L ≤ edgeMass L := by
  have hr := rho_pos L
  have hh := from_test ht hr
  apply le_trans _ ha
  rw [div_eq_mul_inv,← rho,← inv_inv (ZLattice.covolume L MeasureTheory.volume),← rho]
  rw [inv_mul_eq_div,le_div_iff₀ hr]
  exact hh

end Slope

end
end Leech24.Radial
