import Leech24.CompleteGrid
import Leech24.PlanePair

/-!
# A complete four by four grid has no coherent choice of signs
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A] [Binary G]
variable {U V : AddSubgroup G}
variable {x y z t u v a b : G} {r s w h k : A}

namespace Model
variable (m : Model A G)
variable [Fintype G]

theorem impossible_grid (h : Four U) (l n : U → A)
    (hl : ∀ i, m.p (l i) = y+i.val) (hn : ∀ i, m.p (n i) = z+i.val)
    (hg : ∀ i j, m.ok (l i - n j)) : False := by
  have hb (i j : U) (hi : i.val ≠ 0) : l 0 + l i = n j + n (j+i) := by
    apply m.balanced (hg _ _) (hg _ _) (hg _ _) (hg _ _)
    · simp only [hl,hn,AddSubgroup.coe_zero,AddSubgroup.coe_add,pair_cancel,left,zero_add]
    intro he
    rw [hl,hl,add_right_inj,AddSubgroup.coe_zero] at he
    exact hi.symm he
  obtain ⟨u,hu,v,hv,hu',hv',huv⟩ := h.pair
  let i : U := ⟨u,hu⟩
  let j : U := ⟨v,hv⟩
  have a := hb i 0 hu'
  have b := hb i j hu'
  have c := hb j 0 hv'
  have d := hb j i hv'
  rw [zero_add] at a c
  rw [add_comm j i] at b
  have ht : l i = l j := by
    apply m.halve
    calc
      l i + l i = (l 0+l i)+(l 0+l i)-(l 0 + l 0) := by abel
      _ = (l 0+l j)+(l 0+l j)-(l 0 + l 0) := by
        rw [congrArg₂ (· + ·) a b,congrArg₂ (· + ·) c d]
        abel
      _ = l j + l j := by abel
  have he := congrArg m.p ht
  rw [hl,hl,add_right_inj] at he
  exact huv he

end Model

end
end Leech24.Short
