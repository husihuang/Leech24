import Leech24.ParityExhaustion

/-!
# Exhaustion of the parity classes and spanning at squared length eight
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {C : BCode} {h : Golay C} {v w x y : Space} {r t : ℝ}

theorem score_same (he : SameClass h.lattice v w) : score v h = score w h := by
  have hh (r) : slice h v r = slice h w r := by
    ext y
    rw [mem_slice,mem_slice]
    exact and_congr_right fun _ => ⟨he.symm.trans,he.trans⟩
  rw [score,score,hh,hh,hh]

theorem all_classes (hv : v ∈ h.lattice) (hn : ¬ SameClass h.lattice v 0) :
    score v h = 48 := by
  let p := Projection.canonical (twice_le h.lattice)
  have he : Nat.card (Projection.Quot (twice h.lattice) h.lattice) = 2^24 := by
    rw [← p.index,twice_index]
    simp [Space,Ax]
  letI : Finite (Projection.Quot (twice h.lattice) h.lattice) :=
    Nat.finite_of_card_ne_zero (by rw [he]; norm_num)
  letI := Fintype.ofFinite (Projection.Quot (twice h.lattice) h.lattice)
  let a := p.π ⟨v,hv⟩
  have ha : a ≠ 0 := fun ha => hn (same_zero.mpr ((p.kernel _).mp ha))
  have hh : SameClass h.lattice v (p.rep a) :=
    same_iff.mpr ((p.same (v := ⟨v,hv⟩) (w := p.sectionMap a)).mp (p.project_section a).symm)
  exact (score_same hh).trans (score_exact p a ha)

def Shortest (h : Golay C) (v : Space) :=
  ∀ y ∈ h.lattice, SameClass h.lattice v y → q v ≤ q y

theorem short_classes (hv : v ∈ h.lattice) (hs : Shortest h v) (hn : v ≠ 0) :
    q v ≤ 8 ∧ (q v = 8 → Submodule.span ℝ (slice h v 8 : Set Space) = ⊤) := by
  have ha : ¬ SameClass h.lattice v 0 := by
    intro hh
    have hu := hs 0 h.lattice.zero_mem hh
    exact (q_pos hn).not_ge (hu.trans_eq q_zero)
  have hh := all_classes hv ha
  have ht {r : ℝ} (hr : r < q v) : (slice h v r).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨⟨hy,hq⟩,he⟩ := mem_slice.mp hy
    exact hr.not_ge ((hs y hy he).trans_eq hq)
  unfold score at hh
  constructor
  · by_contra! hu
    rw [ht (show 4 < q v by linarith),ht (show 6 < q v by linarith),ht hu] at hh
    norm_num at hh
  intro he
  rw [ht (show 4 < q v by linarith),ht (show 6 < q v by linarith)] at hh
  exact (eight_cap h v).2 (by omega)

end
end Leech24.Cover
