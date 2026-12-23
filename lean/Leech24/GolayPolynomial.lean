import Leech24.GolayBound

/-!
# The twelve shifted polynomial generators in Appendix D.1
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Standard
open Matrix
open scoped Matrix

/-- Coefficient of degree j in X^i (1+X+X^5+X^6+X^7+X^9+X^11)
with the even extension bit in the last coordinate. -/
def poly (i : Idx) (j : Ax) : ZMod 2 :=
  if j.val = 23 ∨ j.val = i.val ∨ j.val = i.val+1 ∨ j.val = i.val+5 ∨
    j.val = i.val+6 ∨ j.val = i.val+7 ∨ j.val = i.val+9 ∨ j.val = i.val+11 then 1 else 0

def polynomialCode := Submodule.span (ZMod 2) (Set.range poly)
def tri : Mat := Matrix.of fun i => left (poly i)
def elimBits : Idx → ℕ := ![1183,2366,636,1272,2544,992,1984,3968,3840,3584,3072,2048]
def elim : Mat := Matrix.of fun i j => if (elimBits i).testBit j.val then 1 else 0

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem poly_check : ∀ i j, gen (left (poly i)) j = poly i j := by decide +kernel

theorem elim_check : ∀ i j, (elim * tri) i j = (1:Mat) i j := by decide +kernel

theorem poly_eq (i : Idx) : gen (left (poly i)) = poly i := funext (poly_check i)

theorem elim_ok : elim * tri = 1 := Matrix.ext (fun i j => elim_check i j)

theorem mul_tri (v : Block) : v ᵥ* tri = ∑ i, v i • left (poly i) := by
  ext j
  rw [vecMul,Finset.sum_apply]
  rfl

theorem polynomial_eq : polynomialCode = starCode := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,poly_eq i⟩
  · rintro _ ⟨x,rfl⟩
    have he : (x ᵥ* elim) ᵥ* tri = x := by rw [vecMul_vecMul,elim_ok,vecMul_one]
    rw [← he,mul_tri,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul,poly_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

theorem polynomial_golay : Golay polynomialCode := polynomial_eq.symm ▸ star_golay

def Λ := star_golay.lattice

theorem standard_set : (Λ : Set Space) = Leech polynomialCode := by
  rw [polynomial_eq]
  exact star_golay.lattice_eq

theorem standard_even : EvenSq (Λ : Set Space) := by
  rw [standard_set]; exact polynomial_golay.even

theorem standard_min : MinSq (Λ : Set Space) 4 := by
  rw [standard_set]; exact polynomial_golay.minimum

theorem standard_root : rootVec ∈ Λ ∧ q rootVec = 4 := by
  have he : rootVec ∈ (Λ : Set Space) := by rw [standard_set]; exact root_mem _
  exact ⟨he,root_norm⟩

theorem standard_hole (i : Ax) (x : Space) (hx : x ∈ Λ) :
    2 ≤ q (axisHole i - x) := by
  apply polynomial_golay.axis_lower
  rw [← standard_set]
  exact hx

end Standard

end
end Leech24.Frame
