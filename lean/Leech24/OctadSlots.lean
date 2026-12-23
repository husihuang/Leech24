import Leech24.TraceElimination

/-!
# Six fixed labels determine the only two possible ordered completions
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

variable {R S : Mult I} {g : Rot}

open Function
variable [DecidableEq I] {s : Finset I}

def patch {X : Type} (c : I → X) (a b : I) (i j : X) := update (update c a i) b j

omit [Fintype I] in
theorem patch_a {X} {x : I → X} (ha : a ≠ b) (u v : X) :
    patch x a b u v a = u := by rw [patch,update_of_ne ha,update_self]

omit [Fintype I] in
theorem patch_b {X} {x : I → X} (a b : I) (u v : X) :
    patch x a b u v b = v := update_self _ _ _

omit [Fintype I] in
theorem patch_rest {X} {x : I → X} {t : I} (ha : t ≠ a) (hb : t ≠ b) (u v : X) :
    patch x a b u v t = x t := by rw [patch,update_of_ne hb,update_of_ne ha]

omit [Fintype I] in
theorem patch_orig {X} (x : I → X) (a b : I) : patch x a b (x a) (x b) = x := by
  simp [patch]

omit [Fintype I] in
theorem patch_swap {X} (x : I → X) (ha : a ≠ b) :
    patch x a b (x b) (x a) = x ∘ Equiv.swap a b := by
  funext t
  by_cases he : t = a
  · subst t; simp [patch_a ha]
  by_cases hf : t = b
  · subst t; simp [patch_b]
  rw [patch_rest he hf,comp_apply,Equiv.swap_apply_of_ne_of_ne he hf]

theorem Oct.agree (hc : Oct c) (hd : Oct d) (ha : a ≠ b)
    (he : ∀ t, t ≠ a → t ≠ b → c t = d t) : labels c = labels d := by
  apply overlap hc.2 hd.2
  let k : Finset I := {a,b}
  have hk : k.card = 2 := card_eq_two.mpr ⟨a,b,ha,rfl⟩
  have ht : kᶜ.image c ⊆ labels c ∩ labels d := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    have hn := mem_compl.mp ht
    rw [show k = {a,b} from rfl,mem_insert,mem_singleton,not_or] at hn
    exact mem_inter.mpr ⟨in_labels _ _,mem_labels.mpr ⟨t,(he t hn.1 hn.2).symm⟩⟩
  have hh := card_le_card ht
  rw [card_image_of_injective _ hc.1,card_compl,hk,hc.order] at hh
  omega

theorem Oct.two_choices (hc : Oct c) (hd : Oct (patch c a b i j)) (ha : a ≠ b) :
    (i = c a ∧ j = c b) ∨ (i = c b ∧ j = c a) := by
  let d := patch c a b i j
  have he (t) (ht : t ≠ a) (hu : t ≠ b) : c t = d t := (patch_rest ht hu i j).symm
  have hl : labels c = labels d := hc.agree hd ha he
  have hh (t) (ht : t = a ∨ t = b) : d t = c a ∨ d t = c b := by
    obtain ⟨u,hu⟩ := mem_labels.mp (hl.symm ▸ in_labels d t : d t ∈ labels c)
    by_cases hv : u = a
    · exact Or.inl (hu.symm.trans (congrArg c hv))
    by_cases hw : u = b
    · exact Or.inr (hu.symm.trans (congrArg c hw))
    have heq := hd.1 ((he u hv hw).symm.trans hu)
    rcases ht with rfl|rfl
    · contradiction
    contradiction
  have hp := hh a (Or.inl rfl)
  have hq := hh b (Or.inr rfl)
  have hne : d a ≠ d b := fun h => ha (hd.1 h)
  simp only [d,patch_a ha,patch_b] at *
  rcases hp with hp|hp
  · exact Or.inl ⟨hp,hq.resolve_left (fun h => hne (hp.trans h.symm))⟩
  exact Or.inr ⟨hp,hq.resolve_right (fun h => hne (hp.trans h.symm))⟩

end
end Leech24.Symmetry
