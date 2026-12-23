import Leech24.OutsideOctad
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod

/-!
# Matching the shortened codes by their affine labels
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C D : BCode} {O T : Finset Ax} {i j : Ax}

theorem bit_binary (x : ZMod 2) (h : x ≠ 0) : x = 1 :=
  (by decide : ∀ x : ZMod 2, x ≠ 0 → x=1) x h

def swapOnes {A : BCode} (u v : A) (i : Ax) (hu : u.val i = 1) (hv : v.val i = 1) :
    A ≃+ A :=
  let f := fun x : A => x + x.val i • (v-u)
  have hf : Function.Involutive f := by
    intro x
    have he : (f x).val i = x.val i := by
      simp [f,hu,hv]
    have hz : ∀ a : A, a+a = 0 := fun a => Subtype.ext (double_word a.val)
    change f x + (f x).val i • (v-u) = _
    rw [he]
    unfold f
    rw [add_assoc,hz,add_zero]
  { toFun := f
    invFun := f
    left_inv := hf
    right_inv := hf
    map_add' := by
      intro x y
      simp only [f,Submodule.coe_add,Pi.add_apply,add_smul]
      abel }

theorem swapOnes_apply {A : BCode} (u v : A) (i : Ax) (hu : u.val i = 1) (hv : v.val i = 1) :
    swapOnes u v i hu hv u = v := by
  change u + u.val i • (v-u) = v
  rw [hu,one_smul,add_sub_cancel]

theorem Marked.outside_dim (h : Marked C O) : finrank (ZMod 2) (OnX C O) = 5 := by
  have he := h.outside_card
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at he
  exact Nat.pow_right_injective (by decide : (1:ℕ)<2) he

theorem match_full (h : Marked C O) (g : Marked D T) :
    ∃ f : OnX C O ≃+ OnX D T, f h.full = g.full := by
  let e := (LinearEquiv.ofFinrankEq (R := ZMod 2) (OnX C O) (OnX D T)
    (h.outside_dim.trans g.outside_dim.symm)).toAddEquiv
  let u := e h.full
  have hn : u ≠ 0 := fun he => h.full_ne (e.injective (he.trans (map_zero e).symm))
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (show supp u.val ≠ ∅ by
    intro he; exact hn (Subtype.ext (supp_inj (he.trans supp_zero.symm))))
  have hu := bit_binary _ (coord_supp.mp hi)
  have hv := bit_binary _ (g.full_bit (u.property.2 hi))
  exact ⟨e.trans (swapOnes u g.full i hu hv),swapOnes_apply u g.full i hu hv⟩

end
end Leech24.Frame
