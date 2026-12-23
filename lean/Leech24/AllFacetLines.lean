import Leech24.VertexSelection

/-!
# Every active constraint at every vertex comes from one of the selected lines
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
open Voronoi
open Real (sqrt)
variable {L : Submodule ℤ Space} {x y w p : Space} {s : ℝ}

structure Selected (L : Submodule ℤ Space) (w : Space) (s : ℝ) (b : Ax → Space) : Prop where
  gap : Gap L w s
  start : b 0 = w
  mem : ∀ i, b i ∈ L
  cols : Columns (φ w ∘ b) (tilt w ∘ b) s
  all : ∀ y ∈ visible L w, ∃ i, y = b i ∨ y = w-b i

theorem Gap.chosen [DiscreteTopology L] (h : Gap L w s) :
    ∃ b, Selected L w s b := by
  obtain ⟨p,hp,b,hb,hw,hi,m,hm⟩ := h.select
  have hmemb (i : Ax) := (hi i).1.1
  have ha : Columns (φ w ∘ b) (tilt w ∘ b) s := by
    refine ⟨⟨h.pos,h.small,?_,?_,fun i => h.upper hp.1 (hi i).1⟩,
      fun i => φ_norm w (b i),?_⟩
    · rw [Function.comp_apply,hw,h.negative]
    · intro i hn
      exact h.positive (hmemb i) (hi i).2 (fun he => hn (hb (he.trans hw.symm)))
    intro i j hn
    exact φ_pair h.min h.mem (hmemb i) (hmemb j) (hb.ne hn)
      (h.distinct hp.1 (hi i).1 (hi j).1 (hi i).2 (hi j).2)
  refine ⟨b,h,hw,hmemb,ha,?_⟩
  intro y hy
  by_contra! he
  have ht : y ∈ L := by
    obtain ⟨_,_,_,hy⟩ := hy
    exact hy.1
  have hw' : y ≠ w := by rw [← hw]; exact (he 0).1
  exact ha.no_extra (h.center hp.1) (fun i => φ_sign h.len hp.1 (hi i).1) m
    (h.pos.le.trans (h.positive ht hy.1 hw')) (hm y hy) (φ_norm w y)
    (fun i => φ_pair h.min h.mem ht (hmemb i) (he i).1 (he i).2)

end
end Leech24.Extraction
