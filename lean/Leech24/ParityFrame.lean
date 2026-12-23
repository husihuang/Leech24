import Leech24.SignsOnFace
import Leech24.Parity

/-!
# A uniform frame construction from any class with a sufficiently long representative
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
open Voronoi
open Real (sqrt)
variable {L : Submodule ℤ Space} {x y w p : Space} {s : ℝ}

def Sourced (L : Submodule ℤ Space) (f : Ax → Space) :=
  ∃ w ∈ L, ∀ i, sqrt 2 • f i + (1/2:ℝ) • w ∈ L

theorem Selected.source {b : Ax → Space} (h : Selected L w s b) :
    Sourced L (φ w ∘ b) := by
  refine ⟨w,h.gap.mem,fun i => ?_⟩
  rw [Function.comp_apply,φ,smul_inv_smul₀ (by positivity),sub_add_cancel]
  exact h.mem i

variable [DiscreteTopology L]

theorem zero_case (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (hw : w ∈ L) (he : q w = 8) :
    ∃ f, Prepared f (fun _ => 0) 0 ∧ Sourced L f := by
  have hl (u : Space) (hu : u ∈ paritySet L w) : 8 ≤ q u := by
    by_contra! ha
    rcases short_unique hm hw hu.2.symm ha he.le with hh|hh
    · rw [hh,he] at ha; exact lt_irrefl _ ha
    rw [hh,q_neg,he] at ha; exact lt_irrefl _ ha
  let S := lines (shell8 L w)
  have ht : Nat.card (↥S) = 24 := by
    simpa [Ax,Space] using (long_counts hm hc hw hl).1
  letI : Finite (↥S) := (lines_finite (class_finite (L := L) w 8)).to_subtype
  letI := Fintype.ofFinite (↥S)
  let e : Ax ≃ ↥S := (Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α := ↥S)).symm.trans ht)).symm
  let a : Ax → Space := fun i => signRep (e i)
  let f : Ax → Space := fun i => (sqrt 2)⁻¹ • (1/2:ℝ) • a i
  have hs (i) : a i ∈ shell8 L w := signRep_mem _
  have hn (i) : q (a i) = 8 := le_antisymm (hs i).2 (hl _ (hs i).1)
  refine ⟨f,⟨le_rfl,by norm_num,by simp,fun i _ => le_rfl,fun i => by norm_num,?_,?_,?_⟩,
    w,hw,?_⟩
  · intro i
    unfold f
    rw [q_smul,q_smul,inv_pow,Real.sq_sqrt (by norm_num),hn]
    norm_num
  · intro i j hij
    obtain ⟨hn,ho⟩ := signRep_distinct (e.injective.ne hij)
    have hp := long_perpendicular hm hl _ (hs i) _ (hs j) hn ho
    simp [f,real_inner_smul_left,real_inner_smul_right,hp]
  · intro ε _
    exact ⟨0,by simp,fun i => by simp⟩
  intro i
  obtain ⟨z,hz,hg⟩ := (hs i).1.2
  unfold f
  rw [smul_inv_smul₀ (by positivity)]
  have hh : a i = w - (z+z) := by rw [← hg]; abel
  rw [hh, show (1/2:ℝ) • (w - (z+z)) + (1/2:ℝ) • w = w-z by module]
  exact L.sub_mem hw hz

theorem prepare (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (hw : w ∈ L) (he : q w = 8*(1-s)) (hs : 0 ≤ s) (hu : s ≤ 1/100) :
    ∃ f t, Prepared f t s ∧ Sourced L f := by
  rcases hs.eq_or_lt with h|h
  · subst s
    obtain ⟨f,hf,ha⟩ := zero_case hm hc hw (by simpa using he)
    exact ⟨f,_,hf,ha⟩
  obtain ⟨b,hb⟩ := Gap.chosen ⟨hm,hc,hw,he,h,hu⟩
  exact ⟨_,_,hb.prepared,hb.source⟩

end
end Leech24.Extraction
