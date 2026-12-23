import Leech24.InvariantTensor

/-!
# Separate the input labels and refine the equality pattern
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

def Separated (c : I → Ax) := ∀ a b, tetrad (c a) = tetrad (c b) → c a = c b

theorem separate (c : I → Ax) (hb : (labels c).card ≤ 5) :
    ∃ d, Same c d ∧ Separated d := by
  let y (a : I) := Fin.castLE (show (labels c).card ≤ 6 by omega)
    ((labels c).equivFin (idx c a))
  have hy (a b : I) : y a = y b ↔ c a = c b := by
    simp only [y,Fin.castLE_injective _ |>.eq_iff,Equiv.apply_eq_iff_eq,idx_eq]
  refine ⟨fun a => seat (y a) 0,fun a b => ⟨fun h => by simp only [(hy a b).mpr h],?_⟩,?_⟩
  · intro h
    apply (hy a b).mp
    simpa using congrArg tetrad h
  intro a b he
  simp only [tetrad_seat] at he
  simp only [he]

abbrev Choice (I : Type) := I → Fin 4

def refineBy (c : I → Ax) (p : Choice I) (a : I) := seat (tetrad (c a)) (p a)

omit [Fintype I] in
@[simp] theorem refine_tet (p : Choice I) (a : I) : tetrad (refineBy c p a) = tetrad (c a) :=
  tetrad_seat _ _

omit [Fintype I] in
@[simp] theorem refine_slot (p : Choice I) (a : I) : slot (refineBy c p a) = p a :=
  slot_seat _ _

omit [Fintype I] in
theorem Separated.finer (h : Separated c) (p : Choice I) : Finer (refineBy c p) c := by
  intro a b he
  apply h
  simpa only [refine_tet] using congrArg tetrad he

def unsplit (c : I → Ax) := univ.filter fun p : Choice I => Same c (refineBy c p)

theorem unsplit_card (c : I → Ax) : (unsplit c).card ≤ 4^(labels c).card := by
  let g (p : Choice I) (k : ↥(labels c)) := p (witness c k)
  have he {p} (hp : p ∈ unsplit c) (a : I) : g p (idx c a) = p a := by
    have h := (mem_filter.mp hp).2
    have e := (h (witness c (idx c a)) a).mp (witness_eq _)
    simpa only [refine_slot] using congrArg slot e
  have hi : Set.InjOn g ↑(unsplit c) := by
    intro p hp q hq e
    funext a
    exact (he hp a).symm.trans ((congrFun e _).trans (he hq a))
  simpa [Fintype.card_fun] using card_le_card_of_injOn (t := univ) g
    (fun _ _ => mem_univ _) hi

end
end Leech24.Symmetry
