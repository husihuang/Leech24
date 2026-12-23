import Leech24.MixedRow

/-!
# A quadratic majorant for the mixed term without any independence premise
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {w a : Word} {i : Ax}

theorem exterior_single (hw : BlockWord N w) (hF : LargeImage N F)
    (ha : ModIn N (basePoint w a)) (he : exterior w a = {i}) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧
      32 ≤ q (F (stripe (supp w) a) + (2*r) • F (basisVec i)) := by
  obtain ⟨m,hm⟩ := exterior_signs hw hF ha
  rw [he] at hm
  exact hm.single

theorem singleton_out (he : exterior w a = {i}) : i ∉ supp w := by
  have ht := exterior_disj w a
  rw [he] at ht
  exact fun hi => Finset.disjoint_left.mp ht hi (Finset.mem_singleton_self _)

theorem single_large (hw : BlockWord N w) (hF : LargeImage N F)
    (hf : frobSq F ≤ (3/4)^2) (ha : ModIn N (basePoint w a)) (he : exterior w a = {i}) :
    16 ≤ (supp w).card := by
  obtain ⟨r,hr,hh⟩ := exterior_single hw hF ha he
  rw [← map_smul,← map_add] at hh
  have ht := hh.trans (frob_upper hf _)
  rw [q_add,real_inner_smul_right,coord_right,stripe_at,if_neg (singleton_out he),
    q_smul,basis_norm,stripe_norm] at ht
  by_contra! hn
  have hl : ((supp w).card:ℝ) ≤ 14 := by
    have := hw.even_card
    exact_mod_cast (show (supp w).card ≤ 14 by omega)
  rcases hr with rfl|rfl <;> linarith

theorem mixed_majorant (hw : BlockWord N w) (hF : LargeImage N F)
    (ha : ModIn N (basePoint w a)) (he : exterior w a = {i}) :
    32 ≤ q (F (stripe (supp w) a)) + 4*(1+extra F i) + 3/2 +
      (8/3)*mixed F i (supp w) a ^ 2 := by
  obtain ⟨r,hr,hh⟩ := exterior_single hw hF ha he
  rw [q_add,q_smul,real_inner_smul_right,real_inner_comm] at hh
  unfold mixed
  have hv := diag_le F i
  rcases hr with rfl|rfl
  · linarith [sq_nonneg (4*⟪F (basisVec i),F (stripe (supp w) a)⟫-3)]
  · linarith [sq_nonneg (4*⟪F (basisVec i),F (stripe (supp w) a)⟫+3)]

theorem single_condition (hw : BlockWord N w) (hF : LargeImage N F)
    (hf : frobSq F ≤ (3/4)^2) (ha : ModIn N (basePoint w a)) (he : exterior w a = {i}) :
    32 ≤ (supp w).card + maxCopies (supp w).card * cost F (supp w) + 4*(1+extra F i) + 3/2 +
      (3/4:ℝ) * maxCopies (supp w).card := by
  have ht (c : block N w) := mixed_majorant hw hF
    (base_add ha (mem_short.mp c.property).1) ((exterior_same _ (mem_short.mp c.property).2).trans he)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun c _ => ht c)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,← Finset.mul_sum] at hs
  have hv := stripe_average hw.exact_grid hF (block N w) (supp w) a
    (fun j _ => hw.copies_bound j)
  have hm := mixed_variance hf (singleton_out he) (block N w) a (fun j _ => hw.copies_bound j)
  have hp : (0:ℝ) < Nat.card (block N w) := by exact_mod_cast Nat.card_pos
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem exclude_single (hw : BlockWord N w) (hF : LargeImage N F)
    (hf : frobSq F ≤ (3/4)^2) (hb : budget F < 0.745)
    (ha : ModIn N (basePoint w a)) (he : exterior w a = {i}) : False := by
  have h := single_condition hw hF hf ha he
  have hs := single_large hw hF hf ha he
  have ht := cost_le F (supp w ∪ exterior w a)
  rw [← cost_add _ (exterior_disj _ _),he,show cost F {i} = extra F i by
    rw [cost,Finset.sum_singleton]] at ht
  have hp := cost_nonneg F (supp w)
  have hk : (supp w).card = 16 ∨ (supp w).card = 18 ∨ (supp w).card = 20 ∨
      (supp w).card = 22 := by have := hw.sizes; omega
  rcases hk with hk|hk|hk|hk <;> rw [hk] at h <;> norm_num [maxCopies] at h <;> linarith

end
end Leech24.Frame
