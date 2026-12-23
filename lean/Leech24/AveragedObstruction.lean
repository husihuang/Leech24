import Leech24.GroupMean
import Leech24.TwoCertificates
import Leech24.SpectralAlternative

/-!
# Reduction to the two explicit finite averages, with all holes in the orbit
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

open Cycles Rigidity

variable {r n : ℕ} [NeZero n] {T : Space ≃L[ℝ] Space}

def transport (A : Hole Standard.Λ (Fin r) (Fin n)) (g : Aut) :
    Hole Standard.Λ (Fin r) (Fin n) where
  center := g.val A.center
  y a i := g.val (A.y a i)
  site a i := by rw [← map_add]; exact (act_mem _ _).mp (A.site a i)
  radius a i := (iso_q _ _).trans (A.radius a i)
  balanced a := by rw [← map_sum,A.balanced,map_zero]
  total x hx := by
    apply g.val.symm.injective
    rw [map_zero]
    apply A.total
    intro a i
    rw [← g.val.inner_map_map,LinearIsometryEquiv.apply_symm_apply,hx]

theorem transport_gram {A : Hole Standard.Λ (Fin r) (Fin n)}
    (ha : IsGram A.y) (g : Aut) : IsGram (transport A g).y :=
  fun a i b j => (g.val.inner_map_map _ _).trans (ha a i b j)

def averageCharge (S : Strain T) (r : Row9) :=
  av fun g => totalCharge (selected r) S (transport hole9.hole g)

theorem obstruction (S : Strain T) (r : Row9)
    (hp : Profitable S r) (hc : DeformedCover T) :
    r.mean.value S.δ < averageCharge S r := by
  apply lt_av
  intro g
  exact cycle_obstruction (transport_gram hole9.metric g) hc S r hp

theorem isometry_of_averages {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
    (he : ∀ {T : Space ≃L[ℝ] Space} (S : Strain T) (r : Row9),
      averageCharge S r = r.mean.value S.δ)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    ∃ U : Rot, ∀ x, x ∈ Standard.Λ ↔ U x ∈ L := by
  apply Packing.isometry_of_incompatibility _ hm hc
  intro T S r hp hd
  exact (obstruction S r hp hd).ne (he S r).symm

end
end Leech24.Symmetry
