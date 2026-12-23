import Leech24.SameLabels
import Leech24.SextetAutomorphism

/-!
# Multilinear forms and their coordinate expansions
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

abbrev Mult (I : Type) := MultilinearMap ℝ (fun _ : I => Space) ℝ

def entry (R : Mult I) (c : I → Ax) := R (fun a => basisVec (c a))

def StableAt (R : Mult I) (g : Rot) := ∀ x : I → Space, R (fun a => g (x a)) = R x
def Stable (R : Mult I) := ∀ g ∈ group24, StableAt R g
def Isotropic (R : Mult I) := ∀ g, StableAt R g

variable {R S : Mult I} {g : Rot}

omit [Fintype I] in
theorem Stable.sub (hr : Stable R) (hs : Stable S) : Stable (R-S) := by
  intro g hg x
  exact congrArg₂ (· - ·) (hr g hg x) (hs g hg x)

omit [Fintype I] in
theorem Isotropic.stable (h : Isotropic R) : Stable R := fun g _ => h g

omit [Fintype I] in
theorem Isotropic.sub (hr : Isotropic R) (hs : Isotropic S) : Isotropic (R-S) :=
  fun g x => congrArg₂ (· - ·) (hr g x) (hs g x)

omit [Fintype I] in
theorem Isotropic.smul (hr : Isotropic R) (t : ℝ) : Isotropic (t • R) :=
  fun g x => congrArg (fun z => t * z) (hr g x)

theorem expand {J : Type} [Fintype J] (R : Mult I) (w : I → J → ℝ) (u : I → J → Ax) :
    R (fun a => ∑ j, w a j • basisVec (u a j)) =
    ∑ f : I → J, (∏ a, w a (f a)) * entry R (fun a => u a (f a)) := by
  rw [R.map_sum (α := fun _ => J) (fun a j => w a j • basisVec (u a j))]
  refine sum_congr rfl fun f _ => ?_
  exact R.map_smul_univ (fun a => w a (f a)) (fun a => basisVec (u a (f a)))

theorem coordinate_formula (R : Mult I) (x : I → Space) :
    R x = ∑ c : I → Ax, (∏ a, x a (c a)) * entry R c := by
  simpa only [basis_sum] using expand R (fun a j => x a j) (fun _ j => j)

theorem entries_zero (he : ∀ c, entry R c = 0) : R = 0 := by
  ext x
  rw [coordinate_formula]
  simp [he]

theorem Stable.same (hr : Stable R) (hc : (labels c).card ≤ 5) (hh : Same c d) :
    entry R c = entry R d := by
  obtain ⟨e,he,hf⟩ := hh.perm hc
  have eq := hr _ (aut_of_code he) (fun a => basisVec (c a))
  simp only [axes_basis,hf] at eq
  exact eq.symm

end
end Leech24.Symmetry
