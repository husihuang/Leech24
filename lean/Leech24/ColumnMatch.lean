import Leech24.LabelMatch

/-!
# Extending an additive identification to a bijection of the sixteen positions
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C D : BCode} {O T : Finset Ax} {i j : Ax}

theorem mixed_cancel (f : C ≃+ D) (i j : Ax)
    (hne : ¬ ∀ c : C, spin c.val i = spin (f c).val j) :
    ∑ c : C, spin c.val i * spin (f c).val j = 0 := by
  obtain ⟨y,hy⟩ := not_forall.mp hne
  have hv : spin y.val i * spin (f y).val j = -1 := by
    rcases spin_cases y.val i with h|h <;> rcases spin_cases (f y).val j with g|g <;>
      simp_all
  let a := fun c : C => spin c.val i * spin (f c).val j
  have he (c : C) : a (c+y) = -a c := by
    simp only [a,map_add,Submodule.coe_add,spin_mul]
    rw [mul_mul_mul_comm,hv,mul_neg_one]
  have hh : ∑ c, a (c+y) = ∑ c, a c := Equiv.sum_comp (Equiv.addRight y) a
  simp only [he,Finset.sum_neg_distrib] at hh
  change ∑ c, a c = 0
  linarith

theorem match_column (h : Marked C O) (g : Marked D T)
    (f : OnX C O ≃+ OnX D T) (hf : f h.full = g.full) (hi : i ∈ Oᶜ) :
    ∃ j ∈ Tᶜ, ∀ c : OnX C O, spin c.val i = spin (f c).val j := by
  by_contra! hn
  have he : ∑ c : OnX C O, spin c.val i * blockSum Tᶜ (f c).val = 0 := by
    simp only [blockSum,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j hj => mixed_cancel f i j (not_forall.mpr (hn j hj))
  have hh : spin h.full.val i = -1 := by norm_num [spin,bit_eq_one.mpr (h.full_bit hi)]
  have he₀ (c : OnX C O) : f c = 0 ↔ c = 0 := map_eq_zero_iff f f.injective
  have he₁ (c : OnX C O) : f c = g.full ↔ c = h.full := by rw [← hf,f.injective.eq_iff]
  simp only [g.outside_sum,he₀,he₁,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',if_pos (Finset.mem_univ _),hh] at he
  have hz : spin (0:OnX C O).val i = 1 := spin_eq_one.mpr rfl
  rw [hz] at he
  norm_num at he

structure OutsideMatch (C D : BCode) (O T : Finset Ax) where
  f : Ax → Ax
  bij : Set.BijOn f (↑(Oᶜ:Finset Ax)) (↑(Tᶜ:Finset Ax))
  lift : ∀ d ∈ OnX D T, ∃ c ∈ OnX C O, ∀ i ∈ Oᶜ, (i ∈ supp c ↔ f i ∈ supp d)

theorem outside_match (h : Marked C O) (g : Marked D T) : Nonempty (OutsideMatch C D O T) := by
  obtain ⟨e,he⟩ := match_full h g
  choose! f hf he' using fun i (hi : i ∈ Oᶜ) => match_column h g e he hi
  have hm : Set.MapsTo f (↑(Oᶜ:Finset Ax)) (↑(Tᶜ:Finset Ax)) := fun i hi => hf i hi
  have hn : Set.InjOn f (↑(Oᶜ:Finset Ax)) := by
    intro i hi j hj heq
    exact h.distinct_columns hi hj (fun c =>
      (he' i hi c).trans ((congrArg (spin (e c).val) heq).trans (he' j hj c).symm))
  have hs := Finset.surjOn_of_injOn_of_card_le f hm hn
    (by rw [h.outsize,g.outsize])
  refine ⟨⟨f,⟨hm,hn,hs⟩,?_⟩⟩
  intro d hd
  let c := e.symm (⟨d,hd⟩ : OnX D T)
  refine ⟨c.val,c.property,fun i hi => ?_⟩
  have hh : spin c.val i = spin d (f i) := by
    rw [he' i hi c]
    unfold c
    rw [e.apply_symm_apply]
  rw [coord_supp,coord_supp,ne_eq,ne_eq,← spin_eq_one,← spin_eq_one,hh]

end
end Leech24.Frame
