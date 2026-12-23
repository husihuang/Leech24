import Leech24.IntrusionIndex
import Leech24.GreenOperator

/-!
# The reconstruction of outer points from the integer marks in Appendix D.7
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

def balancedMarks (m : Fin r → Fin n → ℕ) (k : ℕ) := ∀ a, ∑ i, m a i = k

def reconstruct (H : Hole Standard.Λ (Fin r) (Fin n)) (m : Fin r → Fin n → ℕ) :=
  -ExteriorBounds.dualSum H (fun a i => (m a i:ℝ))

def rowEnergy (f : Fin n → ℕ) :=
  ∑ i, ∑ j, (f i:ℝ) * f j * green i j

theorem reconstruct_inner (hf : Family r n) (hg : IsGram H.y)
    (hm : balancedMarks m k) (a : Fin r) (i : Fin n) :
    ⟪reconstruct H m,H.y a i⟫ = k/(n:ℝ) - m a i := by
  rw [real_inner_comm,reconstruct,inner_neg_right,ExteriorBounds.dualSum,inner_sum,sum_eq_single a]
  · rw [inner_sum]
    simp only [real_inner_smul_right,hf.pair hg,ite_true,mul_sub,mul_ite,mul_one,
      mul_zero,sum_sub_distrib,sum_ite_eq,if_pos (mem_univ _),← sum_mul,← Nat.cast_sum,hm a]
    ring
  · intro b _ hb; simp [inner_sum,real_inner_smul_right,hf.pair hg,hb]
  simp

theorem reconstruct_norm (hf : Family r n) (hg : IsGram H.y) (m : Fin r → Fin n → ℕ) :
    q (reconstruct H m) = ∑ a, rowEnergy (m a) := by
  rw [reconstruct,q_neg,q,← real_inner_self_eq_norm_sq,ExteriorBounds.dualSum,sum_inner]
  apply sum_congr rfl
  intro a _
  rw [inner_sum,sum_eq_single a]
  · rw [sum_inner,rowEnergy]
    apply sum_congr rfl
    intro i _
    rw [inner_sum]
    exact sum_congr rfl fun j _ => by
      rw [real_inner_smul_left,real_inner_smul_right,hf.dual_inner hg,if_pos rfl,mul_assoc]
  · intro b _ he
    simp [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,hf.dual_inner hg,he]
  simp

theorem reconstruct_eq (hf : Family r n) (hg : IsGram H.y) (hm : balancedMarks m k)
    (hx : ∀ a i, ⟪x,H.y a i⟫ = k/(n:ℝ)-m a i) :
    reconstruct H m = x := by
  apply sub_eq_zero.mp
  apply H.total
  intro a i
  rw [inner_sub_left,reconstruct_inner hf hg hm,hx,sub_self]

theorem reconstruct_injective (hf : Family r n) (hg : IsGram H.y)
    (hm : balancedMarks m k) (hm' : balancedMarks m' k)
    (he : reconstruct H m = reconstruct H m') : m = m' := by
  funext a i
  have hx := reconstruct_inner hf hg hm a i
  rw [he,reconstruct_inner hf hg hm'] at hx
  exact_mod_cast (show (m a i:ℝ) = m' a i by linarith only [hx])

end
end Leech24.Intrusion
