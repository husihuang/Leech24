import Leech24.LabelCount
import Leech24.CodeTransitive

/-!
# Comparison of equality patterns and transitivity on at most five labels
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

def witness (c : I → Ax) (k : ↥(labels c)) : I := (mem_labels.mp k.property).choose

@[simp] theorem witness_eq (k : ↥(labels c)) : c (witness c k) = k.val :=
  (mem_labels.mp k.property).choose_spec

theorem witness_inj (c : I → Ax) : Function.Injective (witness c) := by
  intro i j e
  exact Subtype.ext (by simpa using congrArg c e)

def idx (c : I → Ax) (a : I) : ↥(labels c) := ⟨c a,in_labels c a⟩

theorem idx_eq (a b : I) : idx c a = idx c b ↔ c a = c b := Subtype.ext_iff

def Finer (d c : I → Ax) := ∀ a b, d a = d b → c a = c b

theorem Finer.inj (h : Finer d c) :
    Function.Injective (fun k => idx d (witness c k)) := by
  intro x y he
  apply Subtype.ext
  simpa using h _ _ (idx_eq _ _ |>.mp he)

theorem Finer.bound (h : Finer d c) : (labels c).card ≤ (labels d).card := by
  simpa using Fintype.card_le_of_injective _ h.inj

theorem Finer.same (h : Finer d c) (hle : (labels d).card ≤ (labels c).card) :
    Same c d := by
  have hs := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨h.inj,by simp [le_antisymm h.bound hle]⟩
  have hq (a) : d (witness c (idx c a)) = d a := by
    obtain ⟨k,hk⟩ := hs.surjective (idx d a)
    have he := (idx_eq _ _).mp hk
    have hl : k = idx c a := by
      apply Subtype.ext
      simpa only [witness_eq] using h _ _ he
    rwa [← hl]
  exact fun a b => ⟨fun he => by rw [← hq a,← hq b,(idx_eq _ _).mpr he],h _ _⟩

theorem Same.perm (h : Same c d) (hb : (labels c).card ≤ 5) :
    ∃ e, CodeIso polynomialCode polynomialCode e ∧ ∀ a, e (c a) = d a := by
  let f := (labels c).equivFin.symm
  have hin : Function.Injective (fun k => d (witness c (f k))) := by
    intro k l he
    apply f.injective
    apply Subtype.ext
    simpa only [witness_eq] using (h _ _).mpr he
  obtain ⟨e,he,hs⟩ := transitive polynomial_golay polynomial_golay hb
    (fun k => (f k).val) _ (Subtype.val_injective.comp f.injective) hin
  refine ⟨e,he,fun a => ?_⟩
  obtain ⟨k,hk⟩ := f.surjective (idx c a)
  have hk' : (f k).val = c a := congrArg Subtype.val hk
  exact (congrArg e hk'.symm).trans ((hs k).trans ((h _ _).mp ((witness_eq _).trans hk')))

theorem Same.freq_eq (h : Same c d) (a : I) : freq c (c a) = freq d (d a) := by
  unfold freq
  congr 1
  ext k
  rw [mem_positions,mem_positions,h k a]

theorem Same.card (h : Same c d) : (labels c).card = (labels d).card :=
  le_antisymm (Finer.bound (fun a b => (h a b).mpr)) (Finer.bound (fun a b => (h a b).mp))

end
end Leech24.Symmetry
