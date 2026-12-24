import Leech24.GlueComplete

/-!
# The metric comparison and the strict separation at all lattice points
-/
namespace Leech24.SwitchTest
noncomputable section
open scoped Classical

open Finset
variable {e : Bool} {u : InnerKey} {v : OuterKey}
open Matrix
open scoped Matrix
variable {y : Y} {z : Z} {w : Tail} {r : Record} {k : Addr}

theorem Cauchy_int (y : Y) : (totalY y)^2 ≤ 4*normZ y := by
  simp only [totalY,normZ,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (y 0 + (y 1 + (y 2 + y 3)))^2 ≤ 4*((y 0)^2+((y 1)^2+((y 2)^2+(y 3)^2)))
  linarith only [sq_nonneg (y 0-y 1),sq_nonneg (y 0-y 2),sq_nonneg (y 0-y 3),
    sq_nonneg (y 1-y 2),sq_nonneg (y 1-y 3),sq_nonneg (y 2-y 3)]

theorem compare (e : Bool) (r : Record) : 98 * baseQ r ≤ newQ e r := by
  have h1 := normZ_nn r.1
  have h2 := normZ_nn r.2.1
  have h3 := normZ_nn r.2.2
  have hh := Cauchy_int r.1
  cases e <;> norm_num [newQ,deformed,baseQ] <;> linarith [sq_nonneg (r.2.1 2)]

theorem base_pos (h : r ≠ 0) : 0 < baseQ r := by
  have h1 := normZ_nn r.1
  have h2 := normZ_nn r.2.1
  have h3 := normZ_nn r.2.2
  unfold baseQ
  by_contra! hz
  apply h
  exact Prod.ext (normZ_zero (by omega : normZ r.1 = 0)) (Prod.ext
    (normZ_zero (by omega : normZ r.2.1 = 0)) (normZ_zero (by omega : normZ r.2.2 = 0)))

theorem all_safe (h : Compatible e r) (hn : r ≠ 0) : safe (newQ e r) := by
  by_cases he : baseQ r ≤ 16
  · exact tiny_safe ⟨h,base_pos hn,he⟩
  have := compare e r
  unfold safe
  omega

theorem square_mod (a b : ℤ) (h : 2 ∣ a-b) : 4 ∣ a^2-b^2 := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t*(b+t),by rw [show a = b+2*t by omega];ring⟩

theorem integral_base (h : Compatible e r) : 4 ∣ baseQ r := by
  have hs : 4 ∣ ∑ j, ((r.1 j)^2-(shifted e r.2.1)^2) :=
    dvd_sum fun j _ => square_mod _ _ (h.2.1 j)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  change 4 ∣ normZ r.1 - (4:ℤ)*(shifted e r.2.1)^2 at hs
  unfold baseQ
  omega

end
end Leech24.SwitchTest
