import Leech24.GlueKey

/-!
# The entire lattice window and the certified finite computation agree
-/
namespace Leech24.SwitchTest
noncomputable section
open scoped Classical

open Finset
variable {e : Bool} {u : InnerKey} {v : OuterKey}
open Matrix
open scoped Matrix
variable {y : Y} {z : Z} {w : Tail} {r : Record} {k : Addr}

theorem unpack_parity (v : OuterKey) (hv : e = true → digit v.2.2 = 0) :
    2 ∣ bTag v - shifted e (Zblock v) := by
  cases e
  · simp [bTag,shifted,Zblock];omega
  simp [bTag,shifted,Zblock,hv rfl];omega

theorem unpack_total (k : Addr) :
    4 ∣ totalY (Yblock (bTag k.1) k.2) - 2*(Zblock k.1 0 + Zblock k.1 1) ↔
    4 ∣ yd (bTag k.1) k.2 - 2*aTag k.1 := by
  rw [sumY_val]
  change 4 ∣ _ - 2*(digit k.1.1 + digit k.1.2.1) ↔ _
  unfold aTag
  omega

theorem unpack_mem (h : Chosen e k) : unpack k ∈ Tiny e := by
  refine ⟨⟨?_,?_,(unpack_total k).mpr h.2.1⟩,?_,?_⟩
  · intro he
    change 3 ∣ digit k.1.2.2
    rw [h.1.2 he]
    exact dvd_zero _
  · intro j
    have ha := parity_y (bTag k.1) k.2 j
    have hb := unpack_parity k.1 h.1.2
    simpa only [sub_add_sub_cancel] using dvd_add ha hb
  · rw [base_val];exact h.2.2.1
  rw [base_val];exact h.2.2.2

theorem no_tail (h : r ∈ Tiny e) : r.2.2 = 0 := by
  have hs := h.2.2
  rw [baseQ] at hs
  have := normZ_nn r.1
  have := normZ_nn r.2.1
  have := normZ_nn r.2.2
  exact normZ_zero (by omega)

theorem unpack_all (h : r ∈ Tiny e) : ∃ k, Chosen e k ∧ unpack k = r := by
  obtain ⟨y,z,w⟩ := r
  have hs : w = 0 := no_tail h
  subst w
  have hu : normZ y + 4*normZ z + 36*normZ (0 : Tail) ≤ 16 := h.2.2
  have hh := normZ_nn y
  have hz := normZ_nn z
  have ht := normZ_nn (0 : Tail)
  obtain ⟨v,rfl⟩ := Z_all (z := z) (by omega)
  have hv : baseTest e v := by
    constructor
    · rw [← normZ_val];omega
    intro he
    have hd : 3 ∣ digit v.2.2 := h.1.1 he
    have hq : -2 ≤ digit v.2.2 ∧ digit v.2.2 ≤ 2 := by unfold digit;omega
    omega
  have hb : 0 ≤ bTag v ∧ bTag v ≤ 1 := by unfold bTag;omega
  have ho (j : Fin 4) : 2 ∣ y j - bTag v := by
    have ha : 2 ∣ y j - shifted e (Zblock v) := h.1.2.1 j
    have := unpack_parity v hv.2
    omega
  obtain ⟨u,rfl⟩ := Y_all (y := y) (by omega) hb ho
  refine ⟨(v,u),⟨hv,(unpack_total (v,u)).mp h.1.2.2,?_⟩,rfl⟩
  have hh : 0 < baseQ (unpack (v,u)) ∧ baseQ (unpack (v,u)) ≤ 16 := h.2
  rw [base_val] at hh
  exact hh

theorem bijective (e : Bool) : Set.BijOn unpack {k | Chosen e k} (Tiny e) :=
  ⟨fun _ hk => unpack_mem hk,unpack_inj.injOn,fun _ hr => unpack_all hr⟩

theorem tiny_card (e : Bool) : (Tiny e).ncard = wanted e := by
  rw [← (bijective e).image_eq,Set.ncard_image_of_injOn unpack_inj.injOn]
  exact count_addresses e

theorem tiny_safe (h : r ∈ Tiny e) : safe (newQ e r) := by
  obtain ⟨k,hk,rfl⟩ := unpack_all h
  rw [new_val hk.1]
  exact addr_safe hk

end
end Leech24.SwitchTest
