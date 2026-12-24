import Leech24.GlueSpan

/-!
# The exact windows, minima, gaps and the failure of covering in H.5
-/
namespace Leech24.SwitchTest
noncomputable section
open Module
open scoped Classical

open Finset
variable {e : Bool} {u : InnerKey} {v : OuterKey}
open Matrix
open scoped Matrix
variable {y : Y} {z : Z} {w : Tail} {r : Record} {k : Addr}
variable {x : Ambient}

def window (e : Bool) := {x | x ∈ M e ∧ 0 < eucl x ∧ eucl x ≤ 4}

theorem window_equiv (e : Bool) : Set.BijOn embed (Tiny e) (window e) := by
  have he (r : Record) : embed r ∈ window e ↔ r ∈ Tiny e := by
    have ht := original r
    have hu : 0 < baseQ r ↔ (0:ℝ) < (baseQ r:ℝ) := by norm_cast
    have hv : baseQ r ≤ 16 ↔ (baseQ r:ℝ) ≤ 16 := by norm_cast
    simp only [window,Tiny,Set.mem_setOf_eq,embed_mem,hu,hv]
    exact and_congr Iff.rfl (and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith))
  refine ⟨fun r => (he r).mpr,embed_inj.injOn,?_⟩
  intro x hx
  obtain ⟨r,_,rfl⟩ := in_M.mp hx.1
  exact ⟨r,(he r).mp hx,rfl⟩

theorem counts : (window false).ncard = 398 ∧ (window true).ncard = 244 := by
  have h (e : Bool) : (window e).ncard = wanted e := by
    rw [← (window_equiv e).image_eq,Set.ncard_image_of_injOn embed_inj.injOn,tiny_card]
  exact ⟨h false,h true⟩

theorem lower (hx : x ∈ M e) (hn : x ≠ 0) : 2 ≤ form e x := by
  obtain ⟨r,hr,rfl⟩ := in_M.mp hx
  have h : (800:ℝ) ≤ (newQ e r:ℝ) := by
    exact_mod_cast (all_safe hr (by rintro rfl; exact hn (map_zero _))).1
  linarith only [h,deformed_val e r]

def witness : Record := (vLabel,![1,0,0],0)

theorem witness_info (e : Bool) : Compatible e witness ∧ newQ e witness = 800 := by
  cases e <;> unfold Compatible <;> decide +kernel

theorem minimum (e : Bool) : IsLeast (form e '' (↑(M e) \ {0} : Set Ambient)) 2 := by
  obtain ⟨hc,hq⟩ := witness_info e
  constructor
  · have he : form e (embed witness) = 2 := by
      have ht := deformed_val e witness
      rw [hq] at ht
      norm_num at ht;linarith
    refine ⟨embed witness,⟨embed_mem.mpr hc,?_⟩,he⟩
    change embed witness ≠ 0
    intro hz
    rw [hz] at he
    cases e <;> norm_num [form,ss] at he
  rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
  exact lower hx hn

theorem gap (hx : (2:ℝ) • x ∈ M e) : 1/100 ≤ |form e x - 1| := by
  obtain ⟨r,hr,he⟩ := in_M.mp hx
  have ht := deformed_val e r
  rw [he,form_scale] at ht
  by_cases hn : r = 0
  · rw [hn] at ht
    norm_num [newQ,deformed,normZ,totalY] at ht
    exact le_abs.mpr (.inr (by linarith))
  rcases (all_safe hr hn).2 with h|h
  · have hh : (newQ e r:ℝ) ≤ 1584 := by exact_mod_cast h
    exact le_abs.mpr (.inr (by linarith))
  have hh : (1616:ℝ) ≤ (newQ e r:ℝ) := by exact_mod_cast h
  exact le_abs.mpr (.inl (by linarith))

def hole : Ambient := (0,0,Pi.single 0 (3/2))

theorem tail_bound (e : Bool) (x : Ambient) : (x.2.2 0)^2 ≤ form e x := by
  have ht := form_cmp e (x.1,x.2.1,0)
  have h₀ : ss (0 : Fin 17 → ℝ) = 0 := by simp [ss]
  cases e <;> simp [form,eucl,h₀] at ht ⊢ <;>
    linarith only [ss_nn x.1,ss_nn x.2.1,ss_bound x.2.2 0,ht]

theorem fails_cover (hx : x ∈ M e) : 9/4 ≤ form e (hole-x) := by
  obtain ⟨r,hr,rfl⟩ := in_M.mp hx
  refine le_trans ?_ (tail_bound e _)
  have he : (hole-embed r).2.2 0 = 3/2-3*(r.2.2 0:ℝ) := by simp [hole,embed]
  rw [he]
  rcases le_or_gt (r.2.2 0) 0 with h|h
  · have hh : (r.2.2 0:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith
  have hh : (1:ℝ) ≤ (r.2.2 0:ℝ) := by exact_mod_cast (show 1 ≤ r.2.2 0 by omega)
  nlinarith

end
end Leech24.SwitchTest
