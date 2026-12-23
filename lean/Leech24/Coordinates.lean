import Leech24.LinearPoisson
import Leech24.Average
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# From integer coordinates to the actual dual lattice

The condition on an enumerating matrix is membership in the primal
lattice only. In particular the characterization of the dual and the
absence of duplicate frequencies are conclusions.
-/
namespace Leech24
noncomputable section
open Gaussian Torus
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Coordinates (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : Type) [Fintype ι] where
  coord : V ≃ₗ[ℝ] (ι → ℝ)
  pair : ∀ x y, (coord x ⬝ᵥ coord y) = ⟪x, y⟫

namespace Coordinates

def euclidean : Coordinates (EuclideanSpace ℝ ι) ι where
  coord := (EuclideanSpace.equiv ι ℝ).toLinearEquiv
  pair x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl

def ofONB (b : OrthonormalBasis ι ℝ V) : Coordinates V ι where
  coord := b.repr.toLinearEquiv.trans euclidean.coord
  pair x y := by
    rw [← b.repr.inner_map_map x y]
    exact euclidean.pair _ _

variable {C : Coordinates V ι} {A K : Change ι} {S : Set V}

def Enumerates (C : Coordinates V ι) (A : Change ι) (S : Set V) :=
  ∀ v, v ∈ S ↔ ∃ n : ι → ℤ, C.coord v = A (castVec n)

def dualSet (S : Set V) : Set V := {y | ∀ x ∈ S, integral ⟪y, x⟫}

theorem integer_pair (n m : ι → ℤ) : integral (castVec n ⬝ᵥ castVec m) := by
  refine ⟨∑ i, n i * m i, ?_⟩
  unfold dotProduct castVec
  push_cast
  rfl

theorem Enumerates.dual (e : C.Enumerates A S) (h : Paired A K) :
    C.Enumerates K (dualSet S) := by
  classical
  intro y
  constructor
  · intro hy
    let w := K.symm (C.coord y)
    have hw : K w = C.coord y := K.apply_symm_apply _
    have hi (i : ι) : integral (w i) := by
      let x := C.coord.symm (A (Pi.single i 1))
      have hx : C.coord x = A (Pi.single i 1) := C.coord.apply_symm_apply _
      have hmem : x ∈ S := by
        apply (e x).mpr
        refine ⟨Pi.single i 1, ?_⟩
        rw [hx]
        congr 1
        ext j
        simp [castVec, Pi.single_apply]
      have hh := hy x hmem
      rw [← C.pair, hx, ← hw, h, dotProduct_single, mul_one] at hh
      exact hh
    choose m hm using hi
    have hm' : w = castVec m := funext hm
    exact ⟨m, by rw [← hm', hw]⟩
  · rintro ⟨m, hm⟩ x hx
    obtain ⟨n, hn⟩ := (e x).mp hx
    rw [← C.pair, hm, hn, h]
    exact integer_pair m n

theorem Enumerates.double_dual (e : C.Enumerates A S) : dualSet (dualSet S) = S := by
  obtain ⟨K, h⟩ := paired_exists A
  ext x
  exact (((e.dual h).dual h.swap) x).trans (e x).symm

def entry (C : Coordinates V ι) (A : Change ι) (n : ι → ℤ) :=
  C.coord.symm (A (castVec n))

@[simp] theorem to_entry (C : Coordinates V ι) (A : Change ι) (n : ι → ℤ) :
    C.coord (C.entry A n) = A (castVec n) := C.coord.apply_symm_apply _

theorem Enumerates.mem (e : C.Enumerates A S) (n : ι → ℤ) :
    C.entry A n ∈ S := (e _).mpr ⟨n, C.to_entry A n⟩

def Enumerates.equiv (e : C.Enumerates A S) : (ι → ℤ) ≃ S := by
  refine Equiv.ofBijective (fun n => ⟨C.entry A n, e.mem n⟩) ⟨?_, ?_⟩
  · intro n m h
    have he : C.entry A n = C.entry A m := congrArg Subtype.val h
    have ht : castVec n = castVec m := A.injective (C.coord.symm.injective he)
    exact gridEquiv.injective (Subtype.ext ht)
  · intro x
    obtain ⟨n, hn⟩ := (e x).mp x.property
    exact ⟨n, Subtype.ext (C.coord.injective ((C.to_entry _ _).trans hn.symm))⟩

@[simp] theorem Enumerates.equiv_apply (e : C.Enumerates A S) (n : ι → ℤ) :
    (e.equiv n).val = C.entry A n := rfl

/-- Reindex the convergent, modulated formula by the actual lattice and
its dual. The Lebesgue volume factor has the primal determinant. -/
theorem Enumerates.gaussian (e : C.Enumerates A S) {z : ι → ℂ} (hz : good z)
    (x t : V) :
    HasSum (fun k : dualSet S =>
      ((volumeFactor A : ℂ)⁻¹ * prefactor z) *
        (phase ⟪k.val, x⟫ * gauss (Gaussian.dual z) (C.coord (k.val - t))))
      (∑' u : S, wave z (C.coord t) (C.coord (u.val + x))) := by
  obtain ⟨K, h⟩ := paired_exists A
  rw [← (e.dual h).equiv.hasSum_iff, ← e.equiv.tsum_eq]
  simp only [Function.comp_def, Enumerates.equiv_apply, map_add, to_entry, ← C.pair, map_sub]
  exact h.gaussian hz (C.coord x) (C.coord t)

theorem Enumerates.summable (e : C.Enumerates A S) {z : ι → ℂ} (hz : good z) (x : V) :
    Summable fun u : S => gauss z (C.coord (u.val - x)) := by
  rw [← e.equiv.summable_iff]
  simp only [Function.comp_def, Enumerates.equiv_apply, map_sub, to_entry]
  exact hz.summable_shift A (C.coord x)

end Coordinates
end
end Leech24
