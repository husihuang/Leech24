import Leech24.CycleSpan

/-!
# Recovering the coordinates in (D2) from an integer numerator
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {a b : Fin r} {y : Fin r → Fin n → Space}

open Real (sqrt)
def siteNum (z : ZVec) := (sqrt 8)⁻¹ • iv z

def bit (z : ZVec) := z 0 % 2
def codeNum (z : ZVec) : Word := fun i => (((z i-bit z)/2 : ℤ) : ZMod 2)
def liftNum (z : ZVec) : ZVec := fun i => (z i - bit z)/4

def CheckSite (z : ZVec) :=
  (∀ i, gen (left (codeNum z)) i = codeNum z i) ∧
  (2 ∣ tot (liftNum z) - bit z) ∧
  (∀ i, z i = 4*liftNum z i + 2*bits (codeNum z) i + bit z)

instance (z : ZVec) : Decidable (CheckSite z) := by unfold CheckSite; infer_instance

theorem site_mem (z : ZVec) (h : CheckSite z) : siteNum z ∈ Standard.Λ := by
  change siteNum z ∈ (Standard.Λ : Set Space)
  rw [standard_set,polynomial_eq]
  refine ⟨codeNum z,bit z,liftNum z,⟨_,funext h.1⟩,by unfold bit; omega,h.2.1,?_⟩
  unfold siteNum leechPoint
  exact congrArg (fun u => (sqrt 8)⁻¹ • iv u)
    (funext fun i => (h.2.2 i).trans (leechNum_at _ _ _ i).symm)

def ctr (n : ℕ) (z : ZVec) := (n:ℝ)⁻¹ • siteNum z

def relative (n : ℕ) (z v : ZVec) := siteNum v - ctr n z

def offset (n : ℕ) (z v : ZVec) : ZVec := n • v - z

theorem relative_eq (z v : ZVec) :
    relative n z v = (n:ℝ)⁻¹ • siteNum (offset n z v) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold relative ctr siteNum offset
  rw [map_sub,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,smul_sub,
    smul_comm _ (n:ℝ),inv_smul_smul₀ hn]

theorem relative_inner (z v w : ZVec) :
    ⟪relative n z v,relative n z w⟫ =
      (dot (offset n z v) (offset n z w) : ℝ) / (8*n^2) := by
  rw [relative_eq,relative_eq,siteNum,siteNum,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,iv_inner]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

end
end Leech24.Cycles
