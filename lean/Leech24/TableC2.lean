import Leech24.SignedValidity

/-!
# Table C2, with a common deformation for the two centers
-/
namespace Leech24.SignedWeights
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

open Intrusion Frame.Shell
variable {S : Strain P} {j : Fin r → Fin n} {a : Fin r} {i : Fin n}

theorem table_C2 :
    ∃ (P : Space ≃L[ℝ] Space) (S : Strain P), ExampleMap P ∧
      Packing.packingRadius (Stability.deform P) = 1 ∧ S.μ = 1/80 ∧
      (∀ y, 217/220*q y ≤ q (P y)) ∧ q (P (basisVec 2)) = 217/220 ∧
      SignedTest P S hole7 first7 position7 (163/2156) 28 (224/11)
        (120878065593/61048537088) ∧
      SignedTest P S hole9 first9 position9 (113/1188) 35 (1520/99)
        (15407505103/8409747456) := by
  obtain ⟨P,h⟩ := realize
  obtain ⟨S⟩ := strain_exists h.packs (by rw [h.trace]; norm_num)
  refine ⟨P,S,h,h.packing,h.mu S,h.lower,h.attained,?_,?_⟩
  · have he := check_signed h S (Or.inl ⟨rfl,rfl⟩) exact7 level7
      (by decide) (by norm_num [correction]) (by norm_num [Hole.budget,correction])
      h.distance7 (by norm_num)
    norm_num [Hole.budget,correction] at he ⊢
    exact he
  have he := check_signed h S (Or.inr (Or.inl ⟨rfl,rfl⟩)) exact9 level9
    (by decide) (by norm_num [correction]) (by norm_num [Hole.budget,correction])
    h.distance9 (by norm_num)
  norm_num [Hole.budget,correction] at he ⊢
  exact he

end
end Leech24.SignedWeights
