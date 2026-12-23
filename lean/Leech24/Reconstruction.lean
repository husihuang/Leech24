import Leech24.LengthGap
import Leech24.Standardization
import Leech24.OperatorDeviation

/-!
# Reconstruction and uniqueness of the minimizer up to lattice automorphisms
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

open Frame.Shell Rigidity Extraction
variable {v w : Space}

variable {s : Finset Space} {A B : Space →ₗ[ℝ] Space}
  {i : Ax} {u : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}

theorem short_minimizes (h : Carries P L) (he : distortion P ≤ 1/10) : Minimizer P L := by
  obtain ⟨T,ht,ht'⟩ := minimizer_exists L
  have hl : distortion T ≤ 1/10 := ht'.trans_le ((delta_le h).trans he)
  exact ⟨h,(distance_from_short h he).symm.trans ((distance_from_short ht hl).trans ht')⟩

theorem eq_G8 (h : delta L ≤ b) (hb : b ≤ 1/10) :
    Recovers (shortSet L) L ∧ delta L = recoveredDistance (shortSet L) ∧
    recoveredDistance (shortSet L) ≤ b := by
  obtain ⟨P,hp,he⟩ := minimizer_exists L
  have hl := he.trans_le (h.trans hb)
  have hd := (distance_from_short hp hl).trans he
  exact ⟨recovers hp hl,hd.symm,hd.trans_le h⟩

theorem eq_G7 (hm : MinSq (L : Set Space) 4) (h : delta L ≤ b) (hb : b ≤ 1/10) :
    (shortSet L).card = 196560 ∧
    (∀ x ∈ shortSet L, 4 ≤ q x ∧ q x ≤ 4+4*b) ∧
    (∀ x ∈ L, x ≠ 0 → x ∉ shortSet L → 6-6*b ≤ q x) := by
  obtain ⟨P,hp,he⟩ := minimizer_exists L
  exact gap hp hm (he.trans_le h) hb

omit [IsZLattice ℝ L] in
theorem minimizer_orbit (h : delta L ≤ 1/10)
    (hp : Minimizer P L) (ht : Minimizer T L) :
    ∃ g : Symmetry.Aut, ∀ x, T x = P (g.val x) := by
  obtain ⟨hP,heP⟩ := hp
  obtain ⟨hT,heT⟩ := ht
  have hm := moment_identity hP (heP.trans_le h)
  obtain ⟨U,hu⟩ := standardized hm
  obtain ⟨V,hv⟩ := standardized (moment_identity hT (heT.trans_le h))
  let g := V.trans U.symm
  have hi : Function.Injective (correction (shortSet L)) := by
    intro x y he
    have hh := positive_correction (positive_moment hm)
    by_contra hn
    have ht := hh.2 (x-y) (sub_ne_zero.mpr hn)
    rw [map_sub,he,sub_self,inner_zero_left] at ht
    exact (lt_irrefl _ ht)
  have hg (x) : T x = P (g x) := by
    apply hi
    rw [hv,hu]
    exact (U.apply_symm_apply _).symm
  have ha : g ∈ Symmetry.group24 := by
    intro x
    rw [hT,hP,hg]
  exact ⟨⟨g,ha⟩,hg⟩

end
end Leech24.Stability
