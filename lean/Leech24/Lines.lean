import Leech24.LocalGeometry

/-!
# Counting antipodal pairs

Here a line means just {v,−v}, not all scalar multiples of v. We
choose one sign on each pair. All assertions about the cardinality
or span of the resulting family are independent of these choices.
-/
namespace Leech24
noncomputable section
open scoped RealInnerProductSpace
open Module
variable {V : Type*} [NormedAddCommGroup V] {S : Set V} {v w : V}

def pair (v : V) : Set V := {v, -v}
def lines (S : Set V) : Set (Set V) := pair '' S

theorem pair_neg (v : V) : pair (-v) = pair v := by
  ext w
  simp [pair, or_comm]

theorem pair_eq : pair v = pair w ↔ v = w ∨ v = -w := by
  constructor
  · intro h
    have hm : v ∈ pair w := h ▸ (show v ∈ pair v by simp [pair])
    simpa [pair] using hm
  · rintro (rfl | rfl)
    · rfl
    · exact pair_neg _

theorem lines_finite (h : S.Finite) : (lines S).Finite := h.image _

def signRep (a : lines S) := a.property.choose
theorem signRep_mem (a : lines S) : signRep a ∈ S := a.property.choose_spec.1

@[simp] theorem signRep_pair (a : lines S) : pair (signRep a) = a.val :=
  a.property.choose_spec.2

theorem signRep_cover (hv : v ∈ S) : ∃ a : lines S, v = signRep a ∨ v = -signRep a := by
  let a : lines S := ⟨pair v, v, hv, rfl⟩
  exact ⟨a, pair_eq.mp (signRep_pair a).symm⟩

theorem signRep_distinct {a b : lines S} (hne : a ≠ b) :
    signRep a ≠ signRep b ∧ signRep a ≠ -signRep b := by
  have hh : ¬ (signRep a = signRep b ∨ signRep a = -signRep b) := by
    intro h
    exact hne (Subtype.ext (((signRep_pair a).symm.trans (pair_eq.mpr h)).trans (signRep_pair b)))
  exact not_or.mp hh

theorem signRep_span (S : Set V) [NormedSpace ℝ V] :
    Submodule.span ℝ (Set.range (signRep (S := S))) = Submodule.span ℝ S := by
  apply le_antisymm (Submodule.span_mono (by
    rintro _ ⟨a, rfl⟩
    exact signRep_mem a))
  rw [Submodule.span_le]
  intro x hx
  obtain ⟨a, ha⟩ := signRep_cover hx
  have h : signRep a ∈ Submodule.span ℝ (Set.range (signRep (S := S))) :=
    Submodule.subset_span (Set.mem_range_self _)
  rcases ha with rfl | rfl
  · exact h
  · exact Submodule.neg_mem _ h

def signed (a : lines S) (s : Bool) : V := if s then signRep a else -signRep a

theorem signed_mem (hs : ∀ v ∈ S, -v ∈ S) (a : lines S) (s : Bool) : signed a s ∈ S := by
  cases s
  · exact hs _ (signRep_mem a)
  · exact signRep_mem a

theorem signed_pair (a : lines S) (s : Bool) : pair (signed a s) = a.val := by
  cases s <;> simp [signed, pair_neg]

theorem signed_eq_sign (hn : ∀ v ∈ S, v ≠ -v) (a : lines S) {s t : Bool}
    (he : signed a s = signed a t) : s = t := by
  cases s <;> cases t
  · rfl
  · exact False.elim (hn _ (signRep_mem a) he.symm)
  · exact False.elim (hn _ (signRep_mem a) he)
  · rfl

def signedEquiv (hs : ∀ v ∈ S, -v ∈ S) (hn : ∀ v ∈ S, v ≠ -v) : lines S × Bool ≃ S := by
  let f : lines S × Bool → S := fun p => ⟨signed p.1 p.2, signed_mem hs _ _⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨a,s⟩ ⟨b,t⟩ h
    have he : signed a s = signed b t := congrArg Subtype.val h
    have ha : a = b := Subtype.ext (by rw [← signed_pair a s, ← signed_pair b t, he])
    subst b
    exact Prod.ext rfl (signed_eq_sign hn _ he)
  · intro x
    obtain ⟨a, hx | hx⟩ := signRep_cover x.property
    · exact ⟨(a,true), Subtype.ext hx.symm⟩
    · exact ⟨(a,false), Subtype.ext hx.symm⟩

theorem signed_card (hs : ∀ v ∈ S, -v ∈ S) (hn : ∀ v ∈ S, v ≠ -v) :
    Nat.card (↥S) = Nat.card (↥(lines S)) * 2 := by
  rw [← Nat.card_congr (signedEquiv hs hn), Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool]

variable [InnerProductSpace ℝ V]

theorem ne_neg (h : v ≠ 0) : v ≠ -v := by
  intro hv
  have he : v + v = 0 := eq_neg_iff_add_eq_zero.mp hv
  have hh := q_double v
  rw [he, q_zero] at hh
  linarith [q_pos h]

theorem orthogonal_lines_card [FiniteDimensional ℝ V] (hfin : S.Finite) (hn : ∀ v ∈ S, v ≠ 0)
    (hp : Submodule.span ℝ S = ⊤)
    (ho : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → v ≠ -w → ⟪v, w⟫ = 0) :
    Nat.card (↥(lines S)) = finrank ℝ V := by
  classical
  letI : Fintype (↥(lines S)) := (lines_finite hfin).fintype
  have hi : LinearIndependent ℝ (signRep (S := S)) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun _ => hn _ (signRep_mem _))
      (fun _ _ h => ho _ (signRep_mem _) _ (signRep_mem _)
        (signRep_distinct h).1 (signRep_distinct h).2)
  have hs := (signRep_span S).trans hp
  rw [Nat.card_eq_fintype_card]
  exact (finrank_eq_card_basis (Basis.mk hi hs.ge)).symm

end
end Leech24
