import Leech24.GlueCoordinates

/-!
# The congruences describe exactly the stated D4 translates
-/
namespace Leech24.SwitchTest
noncomputable section
open scoped Classical

open Finset
variable {e : Bool} {u : InnerKey} {v : OuterKey}
open Matrix
open scoped Matrix
variable {y : Y} {z : Z} {w : Tail} {r : Record} {k : Addr}

def vLabel : Y := ![2,0,0,0]
def c : Y := ![1,1,1,-1]
def s : Y := ![1,1,1,1]

def offset (e : Bool) (z : Z) := z 0 • vLabel + z 1 • c + (if e then (0:ℤ) else z 2) • s

def twiceD (y : Y) := (∀ j, 2 ∣ y j) ∧ 4 ∣ totalY y

def D4 (y : Y) := 2 ∣ totalY y

theorem twice_iff (y : Y) : twiceD y ↔ ∃ u, D4 u ∧ y = (2:ℤ) • u := by
  constructor
  · rintro ⟨hh,ht⟩
    choose u hu using hh
    have he : y = (2:ℤ) • u := funext hu
    refine ⟨u,?_,he⟩
    rw [he] at ht
    simp only [totalY,Pi.smul_apply,smul_eq_mul,← mul_sum] at ht
    unfold D4 totalY
    omega
  rintro ⟨u,hu,rfl⟩
  refine ⟨fun j => dvd_mul_right _ _,?_⟩
  simp only [totalY,Pi.smul_apply,smul_eq_mul,← mul_sum]
  unfold D4 totalY at hu
  omega

theorem doubled_labels : D4 vLabel ∧ D4 c ∧ D4 s ∧ twiceD (vLabel+c-s) := by
  unfold twiceD D4
  decide +kernel

theorem offset_coord (e : Bool) (z : Z) (j : Fin 4) : 2 ∣ offset e z j - shifted e z := by
  cases e <;> fin_cases j <;> simp [offset,vLabel,c,s,shifted] <;> omega

theorem offset_total (e : Bool) (z : Z) :
    4 ∣ totalY (offset e z) - 2*(z 0 + z 1) := by
  cases e <;> simp [totalY,offset,vLabel,c,s,Fin.sum_univ_succ] <;> omega

theorem translate_iff (e : Bool) (r : Record) :
    Compatible e r ↔ (e = true → 3 ∣ r.2.1 2) ∧ twiceD (r.1 - offset e r.2.1) := by
  have hv := offset_total e r.2.1
  have he : totalY (r.1 - offset e r.2.1) = totalY r.1 - totalY (offset e r.2.1) := by
    simp only [totalY,Pi.sub_apply,sum_sub_distrib]
  unfold Compatible twiceD
  rw [he]
  refine and_congr Iff.rfl (and_congr ?_ (by omega))
  apply forall_congr'
  intro j
  rw [Pi.sub_apply]
  have := offset_coord e r.2.1 j
  omega

theorem add_ok {r' : Record} (h : Compatible e r) (h' : Compatible e r') :
    Compatible e (r + r') := by
  have he : shifted e (r.2.1+r'.2.1) = shifted e r.2.1 + shifted e r'.2.1 := by
    cases e <;> simp [shifted]
    ring
  refine ⟨fun ho => dvd_add (h.1 ho) (h'.1 ho),?_,?_⟩
  · intro j
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,he]
    have := h.2.1 j
    have := h'.2.1 j
    omega
  have ht : totalY (r.1 + r'.1) = totalY r.1 + totalY r'.1 := by
    simp only [totalY,Pi.add_apply,sum_add_distrib]
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,ht]
  have := h.2.2
  have := h'.2.2
  omega

theorem neg_ok (h : Compatible e r) : Compatible e (-r) := by
  have he : shifted e (-r.2.1) = -shifted e r.2.1 := by cases e <;> simp [shifted,add_comm]
  refine ⟨fun ho => dvd_neg.mpr (h.1 ho),?_,?_⟩
  · intro j
    simp only [Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,he]
    have := h.2.1 j
    omega
  have ht : totalY (-r.1) = -totalY r.1 := by simp [totalY]
  simp only [Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,ht]
  have := h.2.2
  omega

theorem zero_ok (e : Bool) : Compatible e 0 := by
  simp [Compatible,shifted,totalY]

end
end Leech24.SwitchTest
