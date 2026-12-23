import Leech24.CycleCriterion
import Leech24.AllSupports7
import Leech24.AllSupports9

/-!
# The cost of subtracting a constant from all displacements on a cycle
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset Rigidity
variable {r n : ℕ} [NeZero n] {i j k : Fin n}
  {g f p d w : Fin n → ℝ} {B ε m : ℝ}
  {v : Turn n} {M : Mask n} {F : Form} {z : Fin n → ℤ} {X : Atlas n}
  {T : Space ≃L[ℝ] Space} {S : Strain T} {A : Hole Standard.Λ (Fin r) (Fin n)}

def RayLimit (r : ℕ) (X : Atlas n) :=
  ∀ z ∈ X.rays, (r:ℤ)*(∑ i, z i) ≤ 120*n

theorem limit7 : RayLimit 4 atlas7 := by unfold RayLimit; decide +kernel
theorem limit9 : RayLimit 3 atlas9 := by unfold RayLimit; decide +kernel

theorem RayLimit.bound [NeZero r] (h : RayLimit r X) (hz : z ∈ X.rays) :
    (∑ i, (z i:ℝ)) ≤ 12*n*(10/(r:ℝ)) := by
  have he : (r:ℝ)*(∑ i, (z i:ℝ)) ≤ 120*n := by exact_mod_cast h z hz
  rw [← mul_div_assoc,le_div_iff₀ (len_pos r)]
  linarith only [he]

theorem Checked.relax [NeZero r] (h : Checked X F) (hr : RayLimit r X)
    (hl : ∀ i, -4.6 ≤ d i) (hz : ε < mean d) (he : 0 ≤ ε) :
    StrictSolution (fun i => d i - ε) (F.score d + 10/r*ε) := by
  apply X.solve
  · rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mean_total]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left hz (len_pos n))
  intro z hm v
  obtain ⟨M,hM⟩ := h.good z hm
  have hp := hM.good (d := d ∘ turn v) (fun i => hl (turn v i))
  rw [F.invariant] at hp
  simp only [Ray.price,codeRay,Function.comp_apply,mul_sub,sum_sub_distrib,← sum_mul] at hp ⊢
  linarith only [hp,mul_le_mul_of_nonneg_right (hr.bound hm) he]

end
end Leech24.Cycles
