import Leech24.DiagramPath

/-!
# The order of the center equals the length of the minimal relation
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {C : BCode} {h : Golay C} {p x y z : Space} {r : ℝ} {l m : List Space}

structure Primitive (L : Submodule ℤ Space) (c : Space) (n : ℕ) : Prop where
  len : 3 ≤ n
  norm : q c = 2
  period : (n:ℝ) • c ∈ L
  exact_order : ∀ k : ℕ, 0 < k → k < n → (k:ℝ) • c ∉ L

theorem Diagram.congr (d : Diagram h p l) (hx : x ∈ l) (hm : m ⊆ l) :
    (m.length:ℝ) • (x-mid l) - net l m ∈ h.lattice := by
  induction m with
  | nil => simp [net]
  | cons y m ih =>
    have ht := h.lattice.add_mem
      (contact_difference (d.short.adm _ hx) (d.short.adm _ (hm List.mem_cons_self)))
      (ih (fun _ hv => hm (List.mem_cons_of_mem _ hv)))
    rw [net_cons,List.length_cons,Nat.cast_succ,add_smul,one_smul]
    convert ht using 1
    abel

theorem Diagram.primitive (d : Diagram h p l) (hx : x ∈ l) :
    Primitive h.lattice (x-mid l) l.length := by
  refine ⟨d.len,d.root hx,?_,?_⟩
  · have hh := d.congr hx (m := l) (fun _ hv => hv)
    rwa [net_full d.short.pos,sub_zero] at hh
  intro k hk hu hc
  obtain ⟨m,hm,he,hq⟩ := d.chain k hk hu
  have ht := d.congr hx hm
  rw [he] at ht
  have hl : net l m ∈ h.lattice := by
    simpa only [sub_sub_cancel] using h.lattice.sub_mem hc ht
  have hn : net l m ≠ 0 := by intro he; rw [he,q_zero] at hq; norm_num at hq
  linarith [min_lattice h _ hl hn]

variable {L : Submodule ℤ Space} {n : ℕ} {c : Space} {k j : ℤ}

theorem Primitive.pos (e : Primitive L c n) : 0 < n := lt_of_lt_of_le (by decide) e.len

theorem Primitive.multiple (e : Primitive L c n) (k : ℤ) : ((n:ℤ)*k:ℤ) • c ∈ L := by
  rw [mul_comm,mul_smul,← Int.cast_smul_eq_zsmul ℝ (n:ℤ),Int.cast_natCast]
  exact L.smul_mem k e.period

theorem Primitive.mod_period (e : Primitive L c n) (k : ℤ) :
    k • c - (k % (n:ℤ)) • c ∈ L := by
  rw [← sub_smul,Int.emod_def,sub_sub_cancel]
  exact e.multiple _

theorem Primitive.mem_iff (e : Primitive L c n) (k : ℤ) :
    k • c ∈ L ↔ (n:ℤ) ∣ k := by
  refine ⟨fun hk => ?_,fun ⟨u,hu⟩ => hu ▸ e.multiple u⟩
  have hh : (k % (n:ℤ)) • c ∈ L := by
    simpa only [sub_sub_cancel] using L.sub_mem hk (e.mod_period k)
  have hn : 0 < (n:ℤ) := by exact_mod_cast e.pos
  have h₁ := Int.emod_nonneg k hn.ne'
  have h₂ := Int.emod_lt_of_pos k hn
  apply Int.dvd_of_emod_eq_zero
  by_contra hv
  apply e.exact_order (k % (n:ℤ)).toNat (by omega) (by omega)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h₁,Int.cast_smul_eq_zsmul]
  exact hh

end
end Leech24.Cover
