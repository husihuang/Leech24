import Leech24.TensorTheorem
import Leech24.GroupMean

/-!
# Averaging products of bilinear forms over the finite group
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


variable [DecidableEq I]

def onOrbit (g : Aut) (L : Bil) : Bil :=
  (L.comp g.val.toLinearEquiv.toLinearMap).compl₂ g.val.toLinearEquiv.toLinearMap

def averaged (L : I → Bil) : Mult (I × Bool) :=
  (Fintype.card Aut : ℝ)⁻¹ • ∑ g : Aut, biProduct (fun k => onOrbit g (L k))

theorem averaged_eq (L : I → Bil) (x : I × Bool → Space) :
    averaged L x = av fun g =>
      ∏ k, L k (g.val (x (k,false))) (g.val (x (k,true))) := by
  rw [averaged,MultilinearMap.smul_apply,MultilinearMap.sum_apply,av_eq,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem averaged_stable (L : I → Bil) : Stable (averaged L) := by
  intro g hg x
  rw [averaged_eq,averaged_eq]
  exact av_right ⟨g,hg⟩ (fun u => ∏ k, L k (u.val (x (k,false))) (u.val (x (k,true))))

def Sym (L : Bil) := ∀ x y, L x y = L y x

theorem averaged_swap (L : I → Bil) (i : I) (hi : Sym (L i)) (x : I × Bool → Space) :
    averaged L (x ∘ Equiv.swap (i,false) (i,true)) = averaged L x := by
  rw [averaged_eq,averaged_eq]
  apply av_congr
  intro g
  apply prod_congr rfl
  intro j _
  by_cases he : j = i
  · subst j
    simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact hi _ _
  simp [Equiv.swap_apply_of_ne_of_ne,he]

theorem orbit_isotropic (L : I → Bil) (h : ∀ k, Sym (L k)) (hn : Fintype.card I ≤ 4) :
    Isotropic (averaged L) := by
  have ht : Fintype.card (I × Bool) ≤ 8 := by rw [Fintype.card_prod,Fintype.card_bool]; omega
  rcases isEmpty_or_nonempty I with hi|hi
  · exact (averaged_stable L).low (by simp)
  obtain ⟨i⟩ := hi
  exact tensor_invariance (averaged_stable L) ht (by simp : (i,false) ≠ (i,true))
    (averaged_swap L i (h i))

end
end Leech24.Symmetry
