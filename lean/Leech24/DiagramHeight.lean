import Leech24.LayerOne

/-!
# Matching the order of the hole center to the root second moment
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {C : BCode} {h : Golay C} {p x y z c : Space} {l : List Space} {n : ℕ}

theorem Lift.contact (a : Lift h.lattice (z-mid l) l.length x)
    (d : Diagram h p l) (hz : z ∈ l) (hy : y ∈ l)
    [DiscreteTopology (neighbor h.lattice (z-mid l))] :
    y-mid l ∈ roots (neighbor h.lattice (z-mid l)) ∧
      (⟪x,y-mid l⟫ = 1 ∨ ⟪x,y-mid l⟫ = 1-l.length) := by
  have he := d.layer hz hy
  have hm := difference_common h he (d.root hy) (d.root hz)
  refine ⟨root_mem.mpr ⟨neighbor_mem.mpr ⟨1,by simpa only [one_smul]⟩,d.root hy⟩,
    a.distinguished (d.primitive hz) (d.root hy) he⟩

theorem Diagram.cox_eq (d : Diagram h p l) (hz : z ∈ l)
    (a : Lift h.lattice (z-mid l) l.length x)
    [DiscreteTopology (neighbor h.lattice (z-mid l))]
    (hi : Isotropic (neighbor h.lattice (z-mid l))) :
    cox (neighbor h.lattice (z-mid l)) = l.length := by
  let N := neighbor h.lattice (z-mid l)
  have e := d.primitive hz
  have g := a.grading e
  have hu := g.cox_upper hi (a.contact d hz hz).1
  have hn : (1:ℝ) < l.length := by exact_mod_cast (show 1 < l.length from
    lt_of_lt_of_le (by decide) d.len)
  have hrel (y : Space) (hy : y ∈ l) : 0 ≤ ⟪y-mid l,rho N x - x⟫ := by
    obtain ⟨hr,hh⟩ := a.contact d hz hy
    rw [inner_sub_right,real_inner_comm x]
    rcases hh with he|he
    · have hp := positive_mem.mpr ⟨hr,show 0 < ⟪x,y-mid l⟫ by linarith⟩
      exact sub_nonneg.mpr (he.trans_le (g.height hp).1)
    have hp := positive_mem.mpr ⟨root_neg hr,show 0 < ⟪x,-(y-mid l)⟫ by
      rw [inner_neg_right]; linarith⟩
    have ht := g.height_upper hi hp
    rw [inner_neg_left] at ht
    unfold N
    linarith
  obtain ⟨y,hy,hneg⟩ : ∃ y ∈ l, ⟪x,y-mid l⟫ < 0 := by
    by_contra! hh
    have hv := net_vanish (x := x) d.short.pos (fun w hw =>
      (hh w hw).trans_eq (real_inner_comm _ _)) hz
    exact g.nonzero _ (a.contact d hz hz).1 ((real_inner_comm _ _).trans hv)
  have hp := positive_mem.mpr ⟨root_neg (a.contact d hz hy).1,
    show 0 < ⟪x,-(y-mid l)⟫ by rw [inner_neg_right]; linarith⟩
  have ht := g.height_upper hi hp
  rw [inner_neg_left] at ht
  have hh := net_vanish d.short.pos hrel hy
  rw [inner_sub_right,real_inner_comm x] at hh
  unfold N at hh
  rcases (a.contact d hz hy).2 with h₁|h₁ <;> linarith

theorem Diagram.impossible (d : Diagram h p l) (hz : z ∈ l)
    [DiscreteTopology (neighbor h.lattice (z-mid l))]
    (hi : Isotropic (neighbor h.lattice (z-mid l))) : False := by
  have e := d.primitive hz
  obtain ⟨x,a⟩ := e.lift
  have he := (a.grading e).rigid hi (d.cox_eq hz a hi) d.short.pos
    (u := mid l) (fun _ hy he => d.side hz a hy he)
  have hn := d.norm
  rw [he,q_zero,excess] at hn
  linarith [d.hr]

def RootMomentLaw :=
  ∀ L : Submodule ℤ Space, ∀ [DiscreteTopology L], Unimodular L → Isotropic L

theorem cover_of_root_moment (law : RootMomentLaw) (h : Golay C) :
    CoversSq (h.lattice : Set Space) 2 := by
  obtain ⟨p,hp,hc⟩ := worst_point h
  by_cases ha : q p ≤ 2
  · intro x
    obtain ⟨y,hy,ht⟩ := hc x
    exact ⟨y,hy,ht.trans ha⟩
  have hr := lt_of_not_ge ha
  obtain ⟨l,hm⟩ := exists_minimal hp hc hr
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos hm.pos
  have d : Diagram h p l := ⟨hp,hr,hm⟩
  have e := d.primitive hz
  letI := e.discrete
  exact False.elim (d.impossible hz (law _ e.unimodular))

end
end Leech24.Cover
