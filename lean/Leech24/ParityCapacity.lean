import Leech24.ThreeShells
import Leech24.BinaryClasses

/-!
# The capacity and span of a parity class without a covering assumption
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {C : BCode} {h : Golay C} {v w x y : Space} {r t : ℝ}

def slice (h : Golay C) (v : Space) (r : ℝ) :=
  (sphere h r).filter fun x => SameClass h.lattice v x

theorem mem_slice : x ∈ slice h v r ↔ (x ∈ h.lattice ∧ q x = r) ∧ SameClass h.lattice v x := by
  rw [slice,Finset.mem_filter,mem_sphere]

theorem neg_slice (hx : x ∈ slice h v r) : -x ∈ slice h v r := by
  obtain ⟨⟨hx,hq⟩,he⟩ := mem_slice.mp hx
  exact mem_slice.mpr ⟨⟨h.lattice.neg_mem hx,(q_neg x).trans hq⟩,he.neg hx⟩

theorem slice_line (hx : x ∈ slice h v r) (hy : y ∈ slice h v t) (hs : r < 8)
    (ht : t ≤ 8) : x = y ∨ x = -y := by
  obtain ⟨⟨_,hr⟩,ha⟩ := mem_slice.mp hx
  obtain ⟨⟨hy,hq⟩,hb⟩ := mem_slice.mp hy
  exact short_unique (min_lattice h) hy (ha.symm.trans hb) (hr.trans_lt hs) (hq.trans_le ht)

theorem short_cap (h : Golay C) (v : Space) (hs : r < 8) : (slice h v r).card ≤ 2 := by
  rcases (slice h v r).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  have hh : slice h v r ⊆ {x,-x} := by
    intro y hy
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact slice_line hy hx hs hs.le
  exact (Finset.card_le_card hh).trans (by
    by_cases he : x = -x
    · rw [Finset.insert_eq_of_mem (Finset.mem_singleton.mpr he)]; simp
    simp [he])

theorem incompatible (hx : x ∈ slice h v r) (hs : r < 8) (ht : t ≤ 8) (hne : r ≠ t) :
    slice h v t = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  apply hne
  rw [← (mem_slice.mp hx).1.2,← (mem_slice.mp hy).1.2]
  rcases slice_line hx hy hs ht with he|he
  · rw [he]
  rw [he,q_neg]

theorem eight_cap (h : Golay C) (v : Space) :
    (slice h v 8).card ≤ 48 ∧ ((slice h v 8).card = 48 →
      Submodule.span ℝ (slice h v 8 : Set Space) = ⊤) := by
  let S : Set Space := slice h v 8
  letI : Fintype (lines S) := (lines_finite (Finset.finite_toSet _)).fintype
  have hn (x : Space) (hx : x ∈ S) : x ≠ 0 := by
    intro he
    have hq := (mem_slice.mp hx).1.2
    rw [he,q_zero] at hq
    norm_num at hq
  have hi : LinearIndependent ℝ (signRep (S := S)) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero (fun _ => hn _ (signRep_mem _))
    intro a b hab
    obtain ⟨⟨_,h₁⟩,ha⟩ := mem_slice.mp (show signRep a ∈ slice h v 8 from signRep_mem a)
    obtain ⟨⟨hb,h₂⟩,hb'⟩ := mem_slice.mp (show signRep b ∈ slice h v 8 from signRep_mem b)
    exact threshold_orthogonal (min_lattice h) hb (ha.symm.trans hb')
      (signRep_distinct hab).1 (signRep_distinct hab).2 h₁ h₂
  have hc := signed_card (S := S) (fun _ hx => neg_slice hx) (fun _ hx => ne_neg (hn _ hx))
  have hh : Nat.card S = (slice h v 8).card := (Nat.card_coe_set_eq S).trans (Set.ncard_coe_finset _)
  rw [hh,Nat.card_eq_fintype_card] at hc
  have hm := hi.fintype_card_le_finrank
  have hd : finrank ℝ Space = 24 := by simp [Space,Ax]
  refine ⟨by omega,fun he => ?_⟩
  letI : Nonempty (lines S) := Fintype.card_pos_iff.mp (by omega)
  rw [← signRep_span S]
  exact hi.span_eq_top_of_card_eq_finrank (by omega)

end
end Leech24.Cover
