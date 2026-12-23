import Leech24.FourUnmarked

/-!
# Finite cycle calculations for the density-preserving construction
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}
variable {c g : Fin r} {v w f : Space} {B : ℝ}

def vProd (i j : Fin n) : ℤ :=
  5*Cycles.edge i j + 9*Cycles.edge (i+1) j + 9*Cycles.edge (i+2) j + 5*Cycles.edge (i+3) j

def wProd (i j : Fin n) : ℤ :=
  Cycles.edge i j - 3*Cycles.edge (i+1) j + 3*Cycles.edge (i+2) j - Cycles.edge (i+3) j

def fProd (j : Fin n) : ℤ := Cycles.edge 0 j - Cycles.edge 2 j

def ProductTest (n : ℕ) [NeZero n] :=
  (∀ i : Fin n, vProd i i = 1 ∧ vProd i (i+1) = 4 ∧ vProd i (i+2) = 4 ∧
      vProd i (i+3) = 1 ∧ wProd i i = 5 ∧ wProd i (i+1) = -10 ∧
      wProd i (i+2) = 10 ∧ wProd i (i+3) = -5) ∧
  (∀ i j : Fin n, 25*vProd i j ≤ (wProd i j)^2) ∧
  fProd (0:Fin n) = 2 ∧ fProd (2:Fin n) = -2 ∧ ∀ j : Fin n, |fProd j| ≤ 2

instance (n : ℕ) [NeZero n] : Decidable (ProductTest n) := by unfold ProductTest; infer_instance

theorem products7 : ProductTest 7 := by decide +kernel
theorem products9 : ProductTest 9 := by decide +kernel

omit [NeZero r] in
theorem Compact.products (h : Compact r n) : ProductTest n := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact products7
  exact products9

omit [NeZero n] [NeZero r] in
theorem Compact.others (h : Compact r n) (a : Fin r) :
    ∃ b c : Fin r, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have he : ∀ a : Fin r, ∃ b c : Fin r, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  exact he a

def longVec (H : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) (i : Fin n) :=
  (5:ℝ) • H.y a i + (9:ℝ) • H.y a (i+1) + (9:ℝ) • H.y a (i+2) + (5:ℝ) • H.y a (i+3)

def skewVec (H : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) (i : Fin n) :=
  H.y a i - (3:ℝ) • H.y a (i+1) + (3:ℝ) • H.y a (i+2) - H.y a (i+3)

def crossVec (H : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) :=
  H.y a 0 - H.y a 2

omit [NeZero r] in
theorem longProd (hg : IsGram H.y) (a b : Fin r) (i j : Fin n) :
    ⟪longVec H a i,H.y b j⟫ = if b=a then (vProd i j:ℝ) else 0 := by
  by_cases he : b=a <;>
    simp [longVec,inner_add_left,real_inner_smul_left,hg _ _ _ _,Cycles.gram,vProd,he]

omit [NeZero r] in
theorem skewProd (hg : IsGram H.y) (a b : Fin r) (i j : Fin n) :
    ⟪skewVec H a i,H.y b j⟫ = if b=a then (wProd i j:ℝ) else 0 := by
  by_cases he : b=a <;>
    simp [skewVec,inner_add_left,inner_sub_left,real_inner_smul_left,hg _ _ _ _,Cycles.gram,wProd,he]

omit [NeZero r] in
theorem crossProd (hg : IsGram H.y) (a b : Fin r) (j : Fin n) :
    ⟪crossVec H a,H.y b j⟫ = if b=a then (fProd j:ℝ) else 0 := by
  by_cases he : b=a <;>
    simp [crossVec,inner_sub_left,hg _ _ _ _,Cycles.gram,fProd,he]

end
end Leech24.Intrusion
