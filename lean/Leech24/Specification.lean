import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

/-!
# Two statements in Euclidean coordinates

This file has no project imports. It specifies the two assertions of the
introduction in terms of the ordinary norm, minima of sets of real numbers
and the coordinate construction of Appendix D.1. The proofs connecting
these assertions to the rest of the project are in SpecificationProof.lean.
-/

namespace Leech24.Specification
noncomputable section
open scoped RealInnerProductSpace Classical

abbrev E := EuclideanSpace ℝ (Fin 24)
abbrev Binary := Fin 24 → ZMod 2

/-- Shift the polynomial with degrees 0, 1, 5, 6, 7, 9, 11 and append a parity bit. -/
def generator (i : Fin 12) (j : Fin 24) : ZMod 2 :=
  if j.val = 23 ∨ j.val ∈ ({i.val, i.val+1, i.val+5, i.val+6, i.val+7,
    i.val+9, i.val+11} : Finset ℕ) then 1 else 0

def code : Set Binary :=
  ↑(Submodule.span (ZMod 2) (Set.range generator))

/-- The set of points (4z + 2c + b·1)/√8 from (D2). -/
def leech : Set E :=
  {x | ∃ (c : Binary) (b : ℤ) (z : Fin 24 → ℤ), c ∈ code ∧ (b = 0 ∨ b = 1) ∧
    2 ∣ (∑ i, z i) - b ∧
    ∀ i, x i = (4*(z i:ℝ) + 2*((c i).val:ℝ) + (b:ℝ)) / Real.sqrt 8}

def Full (L : Submodule ℤ E) : Prop :=
  DiscreteTopology L ∧ Submodule.span ℝ (L : Set E) = ⊤

/-- Both extrema are attained. The second is the smallest closed covering radius. -/
def Radii (L : Submodule ℤ E) (r R : ℝ) : Prop :=
  0 < r ∧
  IsLeast {a : ℝ | ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ = a} (2*r) ∧
  IsLeast {a : ℝ | ∀ p : E, ∃ v ∈ L, dist p v ≤ a} R ∧
  ∃ p : E, ∀ v ∈ L, R ≤ dist p v

/-- Optimality, equality up to similarity, and an explicit attaining example. -/
def A : Prop :=
  (∃ L : Submodule ℤ E, Full L ∧ (L : Set E) = leech ∧ Radii L 1 (Real.sqrt 2)) ∧
  ∀ L : Submodule ℤ E, Full L → ∃ r R, Radii L r R ∧
    Real.sqrt 2 ≤ R/r ∧ (R/r = Real.sqrt 2 ↔
      ∃ a : ℝ, 0 < a ∧ ∃ U : E ≃ₗᵢ[ℝ] E, (fun x => a • U x) '' leech = (L : Set E))

/-- Euclidean norm of the 24 × 24 entries of PᵀP − I. -/
def error (P : E ≃L[ℝ] E) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin 24) ℝ
  Real.sqrt (∑ i, ∑ j, (⟪P (e i),P (e j)⟫ - (if i = j then (1:ℝ) else 0))^2)

/-- One function of the short vectors works for every competitor. -/
def B : Prop :=
  ∃ C : Finset E → E →ₗ[ℝ] E,
    ∀ L : Submodule ℤ E, Full L →
    IsLeast {a : ℝ | ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ = a} 2 →
    ∃ R Δ : ℝ, Radii L 1 R ∧
      IsLeast {t | ∃ P : E ≃L[ℝ] E, P '' leech = (L : Set E) ∧ error P = t} Δ ∧
      2 + min (1/1000000) (Δ/12) ≤ R^2 ∧
      (R^2 = 2 + min (1/1000000) (Δ/12) ↔
        ∃ U : E ≃ₗᵢ[ℝ] E, U '' leech = (L : Set E)) ∧
      (R^2 ≤ 2 + 1/1000000 →
        ∃ S : Finset E, (∀ x, x ∈ S ↔ x ∈ L ∧ x ≠ 0 ∧ ‖x‖^2 < 5) ∧
          (∀ x y, ⟪C S x,y⟫ = ⟪x,C S y⟫) ∧
          (∀ x, x ≠ 0 → 0 < ⟪C S x,x⟫) ∧
          ∃ U : E ≃ₗᵢ[ℝ] E, C S '' (L : Set E) = U '' leech)

end
end Leech24.Specification
