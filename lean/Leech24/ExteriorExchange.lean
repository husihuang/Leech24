import Leech24.ExteriorMean

/-!
# Cancellation between two shortest representatives
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {w a c : Word} {s t : Finset Ax}

theorem exterior_deficit (hw : BlockWord N w) (hF : LargeImage N F)
    (ha : ModIn N (basePoint w a)) (hs : 2 ≤ (exterior w a).card)
    (hb : budget F < 0.745) {b : ℝ} (hu : exteriorCost (exterior w a).card ≤ b) :
    32 ≤ q (F (stripe (supp w) a)) + 4*(exterior w a).card +
      b * (0.745 - cost F (supp w)) := by
  have hv := cost_le F (supp w ∪ exterior w a)
  rw [← cost_add _ (exterior_disj _ _)] at hv
  have hp : 0 ≤ exteriorCost (exterior w a).card := by unfold exteriorCost; split <;> norm_num
  exact (exterior_mean hw hF ha hs).trans (add_le_add le_rfl
    (mul_le_mul hu (by linarith) (cost_nonneg _ _) (hp.trans hu)))

theorem stripe_flip_on (h : s ⊆ supp c) (a : Word) : stripe s (a+c) = -stripe s a := by
  rw [stripe,stripe,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : spin c i = -1 := by rw [spin,mem_supp.mp (h hi)]; norm_num
  rw [spin_mul,he,mul_neg_one,neg_smul]

theorem stripe_fixed_on (h : Disjoint s (supp c)) (a : Word) : stripe s (a+c) = stripe s a := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hz : c i = 0 := by_contra fun ht => Finset.disjoint_left.mp h hi (coord_supp.mpr ht)
  have he : spin c i = 1 := by simp [spin,bit_eq_zero.mpr hz]
  rw [spin_mul,he,mul_one]

theorem stripe_exchange (hN : ExactGrid N) (hF : LargeImage N F)
    (a : Word) (he : 2*width c s = s.card) :
    q (F (stripe s a)) + q (F (stripe s (a+c))) ≤
      2*s.card + s.card*cost F s := by
  let u := s \ supp c
  let v := supp c ∩ s
  have hd : Disjoint u (supp c) := Finset.sdiff_disjoint
  have hv : v ⊆ supp c := Finset.inter_subset_left
  have h' : Disjoint u v := hd.mono_right hv
  have hpart : u ∪ v = s := by ext; simp [u,v]; tauto
  have hn := Finset.card_union_of_disjoint h'
  rw [hpart] at hn
  change 2*v.card = _ at he
  have hu : (u.card:ℝ) = s.card/2 := by
    have ht : (2:ℝ)*u.card = s.card := by exact_mod_cast (show 2*u.card = s.card by omega)
    linarith
  have hw : (v.card:ℝ) = s.card/2 := by
    have ht : (2:ℝ)*v.card = s.card := by exact_mod_cast he
    linarith
  have heq (d : Word) : stripe s d = stripe u d + stripe v d := by
    rw [← stripe_add h',hpart]
  rw [heq,heq,stripe_fixed_on hd,stripe_flip_on hv,← sub_eq_add_neg,map_add,map_sub,
    q_parallelogram]
  have h₁ := stripe_upper hN hF u a
  have h₂ := stripe_upper hN hF v a
  rw [hu] at h₁
  rw [hw] at h₂
  have ht := cost_add F h'
  rw [hpart] at ht
  rw [← ht]
  linarith

theorem no_residual (hw : BlockWord N w) (hF : LargeImage N F) (hb : budget F < 0.745)
    (ha : ModIn N (basePoint w a)) (hh : Shortest N w (exterior w a))
    (hr : ((supp w).card = 8 ∧ (exterior w a).card = 5) ∨
      ((supp w).card = 12 ∧ (exterior w a).card = 3)) : False := by
  obtain ⟨c,hc,he,ht⟩ := second_exterior hh hw hr
  have hs := stripe_exchange hw.exact_grid hF a ht
  have hu : exteriorCost (exterior w a).card ≤ 4 := by
    rw [exteriorCost,if_neg (by omega)]
  have h₁ := exterior_deficit hw hF ha (by omega) hb hu
  have h₂ := exterior_deficit hw hF (base_add ha hc) (by omega) hb (b := 4) (by rwa [he])
  rw [he] at h₂
  have hm := cost_le F (supp w)
  rcases hr with ⟨hk,hf⟩|⟨hk,hf⟩ <;>
    rw [hk] at hs <;> rw [hf] at h₁ h₂ <;> push_cast at hs h₁ h₂ <;> linarith

end
end Leech24.Frame
