import Leech24.ThetaPoint

/-!
# The intermediate lattice data needed for the upper comparison
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

variable {D : Submodule ℤ Space} [DiscreteTopology D] [IsZLattice ℝ D]
  {j : ℕ} {ρ : ℝ} {R : Recipe}

open Short

def mass (j : ℕ) : ℚ := 2*((2:ℚ)^(24-j) - 1)
def limit (j : ℕ) : ℚ := (if j = 18 then 641/1000 else 63/100)*(2:ℚ)^(25-j)
def multiplier (j : ℕ) : ℚ := (2:ℚ)^(j/2)/2048

theorem mass_cast (j : ℕ) : (mass j:ℝ) = 2*((2:ℝ)^(24-j)-1) := by simp [mass]
theorem limit_cast (j : ℕ) : (limit j:ℝ) = Model.cap j := by
  by_cases h : j = 18 <;> simp [limit,Model.cap,Model.alpha,h]

theorem mult_cast (j : ℕ) : (multiplier j:ℝ) = (2:ℝ)^(j/2)/2048 := by simp [multiplier]

structure Source (D : Submodule ℤ Space) [DiscreteTopology D] [IsZLattice ℝ D]
    (j : ℕ) (ρ : ℝ) : Prop where
  min : MinSq (D : Set Space) 4
  dual : ∀ y ∈ recip D, y ≠ 0 → 64/100 ≤ q y
  index : rho D = ρ/2^j
  pos : 85/100 < ρ
  classes : HasSum (fun v : D => weight (q v.val)) (mass j:ℝ)
  short : ∃ N : ℝ, N ≤ (limit j:ℝ) ∧ HasSum (fun v : D => shortWeight (q v.val)) N

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Decomposition L s} {C : BCode} {d ℓ : ℕ}

theorem source (h : Choice e d ℓ C) (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (hr : 85/100 < rho L) : Source (E L C) (d+ℓ) (rho L) := by
  refine ⟨fun x hx hn => hm x (Choice.sub L C hx) hn,fun y hy hn => ?_,?_,hr,?_,?_⟩
  · exact (Choice.dual_min L C hm hc (recip_iff.mp hy) hn).le
  · rw [rho,h.volume,rho,mul_inv_rev,div_eq_mul_inv]
  · rw [mass_cast]; exact h.equation23 hm hc
  obtain ⟨_,hn,hs⟩ := h.equation27 hm
  rw [limit_cast]
  exact ⟨_,hn,hs⟩

end
end Leech24.Auxiliary
