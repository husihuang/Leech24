import Leech24.FrameEntries

/-!
# Norm of a signed block and the averaged diagonal bound
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def stripe (s : Finset Ax) (a : Word) := ∑ i ∈ s, spin a i • basisVec i

theorem stripe_at (s : Finset Ax) (a : Word) (i : Ax) :
    stripe s a i = if i ∈ s then spin a i else 0 := by
  rw [← coord_right (stripe s a) i,stripe,sum_inner]
  simp [real_inner_smul_left,coord_right,basis_at]

theorem stripe_norm (s : Finset Ax) (a : Word) : q (stripe s a) = s.card := by
  rw [q_coord]
  have hh (i) : stripe s a i ^ 2 = if i ∈ s then (1:ℝ) else 0 := by
    rw [stripe_at]; split
    · rw [sq,spin_sq]
    · norm_num
  simp [hh]

theorem stripe_add {s t : Finset Ax} (hd : Disjoint s t) (a : Word) :
    stripe (s ∪ t) a = stripe s a + stripe t a := Finset.sum_union hd

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V}

theorem stripe_form (F : Space →ₗ[ℝ] V) (s : Finset Ax) (a : Word) :
    q (F (stripe s a)) =
      spinForm s (fun i j => ⟪F (basisVec i),F (basisVec j)⟫) a := by
  rw [q,← real_inner_self_eq_norm_sq,stripe,map_sum,sum_inner,spinForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem stripe_dev (F : Space →ₗ[ℝ] V) (s : Finset Ax) (a : Word) :
    q (F (stripe s a)) = s.card + spinForm s (fun i j => err F (i,j)) a := by
  have he (i j : Ax) : err F (i,j) =
      ⟪F (basisVec i),F (basisVec j)⟫ - ⟪basisVec i,basisVec j⟫ := rfl
  have ht : spinForm s (fun i j => ⟪basisVec i,basisVec j⟫) a = s.card :=
    (stripe_form LinearMap.id s a).symm.trans (stripe_norm s a)
  rw [stripe_form,← ht]
  simp only [spinForm,he,mul_sub,Finset.sum_sub_distrib,add_sub_cancel]

theorem stripe_average (hN : ExactGrid N) (hF : LargeImage N F)
    (C : BCode) (s : Finset Ax) (a : Word) {b : ℕ} (hb : ∀ i ∈ s, multiplicity C s i ≤ b) :
    ∑ c : C, q (F (stripe s (a+c.val))) ≤ (Nat.card C:ℝ) * (s.card + b * cost F s) := by
  have hh := spin_budget C s (fun i j => err F (i,j)) a (extra F) (extra_nonneg _)
    (fun i _ j _ => signed_entry hN hF a i j) hb
  simp only [stripe_dev,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  rw [mul_add]
  exact add_le_add le_rfl hh

theorem stripe_upper (hN : ExactGrid N) (hF : LargeImage N F) (s : Finset Ax) (a : Word) :
    q (F (stripe s a)) ≤ s.card + s.card * cost F s := by
  have hh := stripe_average hN hF ⊥ s a (b := s.card)
    (fun i _ => Finset.card_le_card (Finset.filter_subset _ _))
  have ht (c : (⊥ : BCode)) : c.val = 0 := c.property
  simp only [ht,add_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast (Nat.card_pos (α := (⊥ : BCode))))

end
end Leech24.Frame
