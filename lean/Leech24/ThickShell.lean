import Leech24.ShiftNormal

/-!
# Twenty-four distinct lines in a parity class close to its covering threshold
-/
namespace Leech24.Relaxed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Voronoi Filter Metric Finset
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p u y d w x z : V} {a : ℝ}

variable {s : Finset V} {R c B : ℝ} {e : V → ℝ}

open Leech24.Dual
variable [FiniteDimensional ℝ V] [DiscreteTopology L]
variable {v : V}

def thick (L : Submodule ℤ V) (v : V) := {x ∈ paritySet L v | q x ≤ 8.0544}
def High (L : Submodule ℤ V) (v : V) := ∀ x ∈ paritySet L v, 7.99992 ≤ q x

omit [DiscreteTopology L] in
theorem thick_span (hc : CoversSq (L : Set V) 2.000001) (hv : v ∈ L)
    (hh : High L v) : Submodule.span ℝ (thick L v) = ⊤ := by
  by_contra hn
  obtain ⟨u,hu,_,he⟩ := missing_normal hn 0
  obtain ⟨x,hx,hq⟩ := parity_covers hc hv ((0.0092:ℝ) • u)
  rw [q_sub_comm] at hq
  have hb : x ∈ thick L v := by
    have hl := shift_bound x u 307 0.0092
    rw [hu] at hl
    exact ⟨hx,by linarith only [hl,hq]⟩
  rw [q_sub,real_inner_smul_right,real_inner_comm,he x hb,q_smul,hu] at hq
  linarith only [hq,hh x hx]

theorem thick_family (hd : finrank ℝ V = 24) (hc : CoversSq (L : Set V) 2.000001)
    (hv : v ∈ L) (hh : High L v) :
    ∃ f : Fin 24 → V, (∀ i, f i ∈ thick L v) ∧
      ∀ i j, i ≠ j → f i ≠ f j ∧ f i ≠ -f j := by
  let U := thick L v
  letI := (lines_finite (S := U) (class_finite v 8.0544)).fintype
  let g := signRep (S := U)
  have hs : Submodule.span ℝ (Set.range g) = ⊤ :=
    (signRep_span U).trans (thick_span hc hv hh)
  have ht := span_card (Set.finite_range g) hs
  rw [hd] at ht
  have he : Fintype.card (Fin 24) ≤ Fintype.card (↥(lines U)) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    apply ht.trans
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.finite_univ)).trans (Set.ncard_le_card _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  exact ⟨g ∘ e,fun i => signRep_mem _,fun i j h => signRep_distinct (e.injective.ne h)⟩

end
end Leech24.Relaxed
