import Leech24.PolarBasis
import Leech24.RealPoisson

/-!
# Enlargement of the positive theta sum to the dual of the common lattice
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Decomposition L s} {B : BCode} {d ℓ : ℕ}

theorem Choice.theta_upper (c : Choice e d ℓ B)
    (hb : ⇑b' = scaled e.P b r) (ha : 0 < a) (f : ℝ) (hr : ∀ i, 0 < r i) :
    thetaK e.N e.π₀.lifts (ofONB b) (spectrum a f r) ≤
      thetaForm b' (profile a f r) (recip (E L B)) := by
  obtain ⟨A,hA,_⟩ := TwoLifts.gamma_volume grid_even e.π₀.faithful e.π₀.sub e.π₀.lifts_mem
    grid_vol c.small.radical b
  have hg := good_spectrum ha f hr
  have hs := thetaK_hasSum (N := e.N) hA hg
  let K := {u : e.π₀.lifts.gamma // Dual e.N (u.val+u.val)}
  let ι : K → recip (E L B) := fun u =>
    ⟨pull e.P u.val.val,recip_iff.mpr (c.common _ u.val.property u.property)⟩
  have hi : Function.Injective ι := by
    intro u v he
    exact Subtype.ext (Subtype.ext (pull_inj e.P (congrArg (fun x : recip (E L B) => x.val) he)))
  rw [← hs.tsum_eq]
  refine Summable.tsum_le_tsum_of_inj ι hi (fun _ _ => (Real.exp_pos _).le) ?_
    hs.summable (lattice_form (recip (E L B)) b' (profile_pos ha f hr))
  intro u
  exact le_of_eq (congrArg (fun x : ℝ => Real.exp (-x)) (polar_form hb ha f hr u.val.val).symm)

end
end Leech24.Intermediate
