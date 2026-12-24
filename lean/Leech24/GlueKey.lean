import Leech24.GlueCoordinates

/-!
# Exact address range and uniqueness of the two blocks
-/
namespace Leech24.SwitchTest
noncomputable section
open scoped Classical

open Finset
variable {e : Bool} {u : InnerKey} {v : OuterKey}
open Matrix
open scoped Matrix
variable {y : Y} {z : Z} {w : Tail} {r : Record} {k : Addr}

theorem digit_inj : Function.Injective digit := by
  intro a b he
  unfold digit at he
  exact Fin.ext (by omega)

theorem adjusted_inj (b : ℤ) : Function.Injective (adjusted b) := by
  intro i j he
  apply digit_inj
  unfold adjusted at he
  omega

theorem Z_inj : Function.Injective Zblock := by
  rintro ⟨a,b,c⟩ ⟨d,f,g⟩ he
  exact Prod.ext (digit_inj (congrFun he 0)) (Prod.ext (digit_inj (congrFun he 1))
    (digit_inj (congrFun he 2)))

theorem Y_inj (b : ℤ) : Function.Injective (Yblock b) := by
  rintro ⟨i,j,l,r⟩ ⟨s,t,w,d⟩ he
  exact Prod.ext (adjusted_inj b (congrFun he 0)) (Prod.ext (adjusted_inj b (congrFun he 1))
    (Prod.ext (adjusted_inj b (congrFun he 2)) (adjusted_inj b (congrFun he 3))))

theorem unpack_inj : Function.Injective unpack := by
  rintro ⟨v,u⟩ ⟨z,y⟩ he
  have hz : v = z := Z_inj (congrArg (fun r : Record => r.2.1) he)
  subst z
  exact Prod.ext rfl (Y_inj _ (congrArg Prod.fst he))

theorem digit_all (b : ℤ) (hb : b^2 ≤ 4) : ∃ j, digit j = b := by
  have ht : -2 ≤ b ∧ b ≤ 2 := by constructor <;> nlinarith
  exact ⟨⟨(b+2).toNat,by omega⟩,by simp only [digit];omega⟩

theorem adjusted_all (t b : ℤ) (ht : t^2 ≤ 16) (hb : 0 ≤ b ∧ b ≤ 1) (hd : 2 ∣ t-b) :
    ∃ j, adjusted b j = t := by
  have ht' : -4 ≤ t ∧ t ≤ 4 := by constructor <;> nlinarith
  obtain ⟨d,hd⟩ := hd
  have hv : -2 ≤ d ∧ d ≤ 2 := by omega
  obtain ⟨j,hj⟩ := digit_all d (by nlinarith [hv.1,hv.2])
  exact ⟨j,by rw [adjusted,hj];omega⟩

theorem Z_all (hz : normZ z ≤ 4) : ∃ v, Zblock v = z := by
  choose f hf using fun i => digit_all (z i) ((one_sq z i).trans hz)
  refine ⟨(f 0,f 1,f 2),?_⟩
  funext j
  fin_cases j <;> exact hf _

theorem Y_all {b : ℤ} (hy : normZ y ≤ 16) (hb : 0 ≤ b ∧ b ≤ 1)
    (hh : ∀ j, 2 ∣ y j-b) : ∃ u, Yblock b u = y := by
  choose f hf using fun i => adjusted_all (y i) b ((one_sq y i).trans hy) hb (hh i)
  refine ⟨(f 0,f 1,f 2,f 3),?_⟩
  funext j
  fin_cases j <;> exact hf _

theorem parity_y (b : ℤ) (u : InnerKey) (j : Fin 4) : 2 ∣ Yblock b u j - b := by
  fin_cases j <;> simp [Yblock,adjusted]

end
end Leech24.SwitchTest
