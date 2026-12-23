import Leech24.MarkedPairs

/-!
# Equivalence of marked binary Golay codes
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C D : BCode} {O T : Finset Ax} {i j : Ax}

def relabel (e : Equiv.Perm Ax) (x : Word) : Word := x ∘ e.symm

@[simp] theorem relabel_apply (e : Equiv.Perm Ax) (x : Word) (i : Ax) :
    relabel e x (e i) = x i := by simp [relabel]

theorem relabel_inv (e : Equiv.Perm Ax) (x : Word) :
    relabel e.symm (relabel e x) = x := by ext i; simp [relabel]

theorem relabel_inj (e : Equiv.Perm Ax) : Function.Injective (relabel e) :=
  Function.LeftInverse.injective (relabel_inv e)

theorem relabel_trans (e f : Equiv.Perm Ax) (x : Word) :
    relabel (e.trans f) x = relabel f (relabel e x) := rfl

def CodeIso (C D : BCode) (e : Equiv.Perm Ax) :=
  ∀ x : Word, x ∈ C ↔ relabel e x ∈ D

variable {m : OutsideMatch C D O T}

theorem MatchedPairs.transport (p : MatchedPairs m) (h : Marked C O) (g : Marked D T)
    {c : Word} (hc : c ∈ C) :
    ∃ d ∈ D, supp d ∩ Tᶜ = m.right c ∧ (p.a ∈ supp c ↔ p.b ∈ supp d) := by
  obtain ⟨y,hy,ht⟩ := m.transport h g hc
  by_cases hb : p.a ∈ supp c ↔ p.b ∈ supp y
  · exact ⟨y,hy,ht,hb⟩
  refine ⟨y+word T,D.add_mem hy g.oct,(toggle_outside y T).trans ht,?_⟩
  rw [toggle_at,if_pos p.dst]
  tauto

theorem MatchedPairs.maps (p : MatchedPairs m) (h : Marked C O) (g : Marked D T)
    {c : Word} (hc : c ∈ C) : relabel p.perm c ∈ D := by
  obtain ⟨d,hd,he,hb⟩ := p.transport h g hc
  have hh (i : Ax) : i ∈ supp c ↔ p.onAxes i ∈ supp d := by
    by_cases hs : i ∈ O
    · by_cases hn : i=p.a
      · rwa [hn,p.at_base]
      have hi := Finset.mem_erase.mpr ⟨hn,hs⟩
      obtain ⟨x,hx,y,hy,ht,hu,hv⟩ := p.pairs i hi
      have hf := Finset.mem_erase.mp (p.bij.mapsTo hi)
      have hk := m.interParity h g hc hx hd hy he ht
      rw [hu,hv] at hk
      have hp := (pair_card_test (Ne.symm hn) (supp c ∩ O)).symm.trans
        ((iff_of_eq (congrArg (fun z : ℕ => z=0) hk)).trans
          (pair_card_test (Ne.symm hf.1) (supp d ∩ T)))
      simp only [Finset.mem_inter,p.src,p.dst,hs,hf.2,and_true] at hp
      rw [p.at_inner hi]
      tauto
    rw [p.at_outer (Finset.mem_compl.mpr hs)]
    exact m.agrees_of_right he i (Finset.mem_compl.mpr hs)
  have hm : relabel p.perm c = d := by
    apply supp_inj
    ext j
    obtain ⟨i,rfl⟩ := p.perm.surjective j
    rw [coord_supp,relabel_apply,← coord_supp]
    exact hh i
  rwa [hm]

theorem iso_of_map (h : Golay C) (g : Golay D) (e : Equiv.Perm Ax)
    (hm : ∀ x ∈ C, relabel e x ∈ D) : CodeIso C D e := by
  let f : C → D := fun x => ⟨relabel e x.val,hm _ x.property⟩
  have hf : Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card,h.size,g.size]
    exact ⟨fun x y he => Subtype.ext (relabel_inj e (congrArg Subtype.val he)),rfl⟩
  intro x
  refine ⟨hm x,fun hx => ?_⟩
  obtain ⟨y,hy⟩ := hf.2 ⟨_,hx⟩
  exact (show y.val=x from relabel_inj e (congrArg Subtype.val hy)) ▸ y.property

theorem marked_iso (h : Marked C O) (g : Marked D T) :
    ∃ e, CodeIso C D e ∧ ∀ i, e i ∈ T ↔ i ∈ O := by
  obtain ⟨m⟩ := outside_match h g
  obtain ⟨p⟩ := match_pairs h g m
  exact ⟨p.perm,iso_of_map h.toGolay g.toGolay p.perm (fun _ hc => p.maps h g hc),
    fun _ => p.inner_iff⟩

end
end Leech24.Frame
