import Leech24.GlueReal
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The two glued lattices have full rank in dimension 24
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

def group (e : Bool) : AddSubgroup Ambient where
  carrier := {x | ∃ r, Compatible e r ∧ embed r = x}
  zero_mem' := ⟨0,zero_ok e,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨r,h,rfl⟩ ⟨t,h',rfl⟩
    exact ⟨r+t,add_ok h h',map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨r,h,rfl⟩
    exact ⟨-r,neg_ok h,map_neg _ _⟩

def M (e : Bool) : Submodule ℤ Ambient := (group e).toIntSubmodule

theorem in_M : x ∈ M e ↔ ∃ r, Compatible e r ∧ embed r = x := Iff.rfl

theorem embed_mem : embed r ∈ M e ↔ Compatible e r := by
  rw [in_M]
  exact ⟨by rintro ⟨u,hu,he⟩; rwa [← embed_inj he],fun h => ⟨r,h,rfl⟩⟩

theorem dim24 : finrank ℝ Ambient = 24 := by
  simp [Ambient,finrank_prod]

theorem integral (h : x ∈ M e) : ∃ n : ℤ, eucl x = n := by
  obtain ⟨r,hr,rfl⟩ := in_M.mp h
  obtain ⟨n,hn⟩ := integral_base hr
  have ht := original r
  rw [hn] at ht
  push_cast at ht
  exact ⟨n,by linarith⟩

theorem ss_bound {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : (a i)^2 ≤ ss a :=
  single_le_sum (f := fun j => (a j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem ss_trivial {n : ℕ} {a : Fin n → ℝ} (h : ss a ≤ 0) : a = 0 :=
  funext fun i => sq_eq_zero_iff.mp (le_antisymm ((ss_bound a i).trans h) (sq_nonneg _))

theorem eucl_pos (hx : x ≠ 0) : 0 < eucl x := by
  by_contra! h
  unfold eucl at h
  have h1 := ss_nn x.1
  have h2 := ss_nn x.2.1
  have h3 := ss_nn x.2.2
  apply hx
  exact Prod.ext (ss_trivial (by linarith : ss x.1 ≤ 0)) (Prod.ext
    (ss_trivial (by linarith : ss x.2.1 ≤ 0)) (ss_trivial (by linarith : ss x.2.2 ≤ 0)))

theorem form_pos (e : Bool) (hx : x ≠ 0) : 0 < form e x :=
  lt_of_lt_of_le (mul_pos (by norm_num) (eucl_pos hx)) (form_cmp e x)

instance discrete (e : Bool) : DiscreteTopology (M e) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have he : ({0} : Set (M e)) = {x : M e | eucl x.val < 1} := by
    ext x
    simp only [Set.mem_singleton_iff,Set.mem_setOf_eq]
    constructor
    · rintro rfl;norm_num [eucl,ss]
    intro ht
    by_contra hn
    have hp := eucl_pos (x := x.val) (fun he => hn (Subtype.ext he))
    obtain ⟨n,h⟩ := integral x.property
    rw [h] at ht hp
    have h₀ : 0 < n := by exact_mod_cast hp
    have h₁ : n < 1 := by exact_mod_cast ht
    omega
  rw [he]
  exact isOpen_lt (by unfold eucl ss;fun_prop) continuous_const

theorem times12 (e : Bool) (r : Record) : Compatible e ((12:ℤ) • r) := by
  refine ⟨?_,?_,?_⟩
  · intro _
    change 3 ∣ 12*r.2.1 2
    omega
  · intro j
    cases e <;> simp [shifted] <;> omega
  simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,totalY,← mul_sum]
  omega

theorem embed_span (e : Bool) (r : Record) :
    embed r ∈ Submodule.span ℝ (M e : Set Ambient) := by
  have hh := (Submodule.span ℝ (M e : Set Ambient)).smul_mem (1/12:ℝ)
    (Submodule.subset_span (embed_mem.mpr (times12 e r)))
  rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ,smul_smul] at hh
  norm_num at hh
  exact hh

end
end Leech24.SwitchTest
