import Leech24.NearEdgeMidpoint
import Leech24.Weight

/-!
# Two Delaunay edges in one parity class lie on the same line
-/
namespace Leech24.Selection
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Tiling Tiling.Near
variable {L E : Submodule ℤ Space} {v w x y : Space} {i j : Node}

def isEdge (L : Submodule ℤ Space) (v : Space) : Prop :=
  v ≠ 0 ∧ ∃ b, Tiling.Near.Legal L b ∧ ∃ i j, b i = 0 ∧ b j = v

theorem isEdge.of_sites {b : Node → Space} (h : Tiling.Near.Legal L b) (hne : i ≠ j) :
    isEdge L (b j - b i) :=
  ⟨sub_ne_zero.mpr (h.ind.injective.ne hne.symm),Tiling.shift (-b i) b,
    h.translate (L.neg_mem (h.mem i)),i,j,neg_add_cancel _,by unfold Tiling.shift; abel⟩

theorem isEdge.minimal (h : isEdge L v) (hx : x ∈ paritySet L v) : q v ≤ q x := by
  obtain ⟨_,b,hb,i,j,hi,hj⟩ := h
  obtain ⟨c,d,_,hc,he,_⟩ := hb.ball
  obtain ⟨z,hz,h⟩ := hx.2
  have ha := hc z hz
  have hu := hc (v-z) (L.sub_mem (hj ▸ hb.mem j) hz)
  have h0 : q c = d := by simpa [hi] using he i
  have h1 : q (c-v) = d := by rw [← hj,he]
  have h₂ := q_parallelogram (c-z) (c-(v-z))
  rw [show c-z-(c-(v-z)) = x by rw [show x = v-(z+z) by rw [← h,sub_sub_cancel]]; abel,
    show c-z+(c-(v-z)) = c+(c-v) by abel] at h₂
  have h₃ := q_parallelogram c (c-v)
  rw [sub_sub_cancel] at h₃
  linarith only [h₂,h₃,h0,h1,ha,hu]

theorem isEdge.same (h : isEdge L v) (g : isEdge L x) (hx : SameClass L v x) :
    v = x ∨ v = -x := by
  obtain ⟨_,b,hb,i,j,hi,hj⟩ := h
  obtain ⟨_,a,ha,k,l,hk,hl⟩ := g
  obtain ⟨z,hz,he⟩ := hx
  have hv : v = z+z+x := (sub_eq_iff_eq_add.mp he)
  have hu : b i + b j = Tiling.shift z a k + Tiling.shift z a l := by
    simp only [Tiling.shift,hi,hj,hk,hl,zero_add,add_zero,hv,add_assoc]
  have ht := hb.ends (ha.translate hz) hu
  simp only [Tiling.shift,hi,hj,hk,hl,add_zero] at ht
  rcases ht with ⟨rfl,h⟩|⟨h,rfl⟩
  · exact Or.inl (by simpa using h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h.symm)

end
end Leech24.Selection
