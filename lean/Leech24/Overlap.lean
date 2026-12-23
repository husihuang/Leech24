import Leech24.TriangleSigns

/-!
# Overlapping triples force consistency of the signs

The strict step uses T < 8g. No distinctness of the four lengths
is required.
-/
namespace Leech24.Switch
noncomputable section
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {a b c d : V} {g : ℝ}

namespace Quad
variable {x : Quad V}

def aim (s g : ℝ) (a b c : V) :=
  Tri (s-δ a-δ b-δ c-4*g) (cross b c) (cross a c) (cross a b)

def star (x : Quad V) :=
  cross x.a x.b ≤ 0 ∧ cross x.a x.c ≤ 0 ∧ cross x.a x.d ≤ 0

def obtuse (x : Quad V) :=
  cross x.a x.b < 0 ∧ cross x.a x.c < 0 ∧ cross x.a x.d < 0 ∧
  cross x.b x.c < 0 ∧ cross x.b x.d < 0 ∧ cross x.c x.d < 0

def edgeSum (x : Quad V) :=
  cross x.a x.b + cross x.a x.c + cross x.a x.d +
    cross x.b x.c + cross x.b x.d + cross x.c x.d

theorem overlap (hm : MinSq (L : Set V) 4) (h : Good L x) (ht : x.total < 8*g)
    {s : ℝ} (ha : s ≤ δ x.a) (hb : s ≤ δ x.b) (hc : s ≤ δ x.c) (hd : s ≤ δ x.d)
    (ho : star x) (habc : aim s g x.a x.b x.c) (habd : aim s g x.a x.b x.d)
    (hacd : aim s g x.a x.c x.d) (hbcd : aim s g x.b x.c x.d) :
    obtuse x ∧ edgeSum x ≤ -(3/2)*x.total + 2*s - 8*g := by
  unfold aim at habc habd hacd hbcd
  obtain ⟨h1,h2,h3⟩ := ho
  have i1 := habc.lower
  have i2 := habd.lower
  have i3 := hacd.lower
  have i4 := hbcd.lower
  have j1 := h.ab.bounds hm
  have j2 := h.ac.bounds hm
  have j3 := h.ad.bounds hm
  have j4 := h.bc.bounds hm
  have j5 := h.bd.bounds hm
  have j6 := h.cd.bounds hm
  unfold total at ht
  have h₁ := habc.aligned h2 h1 (by linarith only [ht,i4,j1,j2,j5,j6,hb,hc])
    (by linarith only [ht,i3,j1,j4,j3,j6,ha,hc])
    (by linarith only [ht,i2,j2,j4,j3,j5,ha,hb])
  have h₂ := habd.aligned h3 h1 (by linarith only [ht,i4,j1,j3,j4,j6,hb,hd])
    (by linarith only [ht,i3,j1,j5,j2,j6,ha,hd])
    (by linarith only [ht,i1,j3,j5,j2,j4,ha,hb])
  have h₃ := hacd.aligned h3 h2 (by linarith only [ht,i4,j2,j3,j4,j5,hc,hd])
    (by linarith only [ht,i2,j2,j6,j1,j5,ha,hd])
    (by linarith only [ht,i1,j3,j6,j1,j4,ha,hc])
  refine ⟨⟨h₁.2.2,h₁.2.1,h₂.2.1,h₁.1,h₂.1,h₃.1⟩, ?_⟩
  simp only [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos h3,
    abs_of_neg h₁.1, abs_of_neg h₂.1, abs_of_neg h₃.1] at i1 i2 i3 i4
  unfold edgeSum total
  linarith only [i1,i2,i3,i4]

/-- Estimate (6) is enough for both the deep line and all four
strict inequalities in the opposite quadruple. -/
theorem negative_and_positive (hm : MinSq (L : Set V) 4) (h : Good L x)
    (hgap : Gap L g) (ht : x.total < 8*g) {s : ℝ} (hs : 4*s ≤ x.total)
    (hp : positive g x) (hedge : edgeSum x ≤ -(3/2)*x.total + 2*s - 8*g) :
    δ x.E.a ≤ -2*g ∧ positive g x.O := by
  have he : edgeSum x ≤ -x.total - 8*g := by linarith
  unfold edgeSum at he
  have ha := (abs_le.mp (h.ab.bounds hm)).1
  have hb := (abs_le.mp (h.ac.bounds hm)).1
  have hc := (abs_le.mp (h.ad.bounds hm)).1
  have hd := (abs_le.mp (h.bc.bounds hm)).1
  have hi := (abs_le.mp (h.bd.bounds hm)).1
  have hj := (abs_le.mp (h.cd.bounds hm)).1
  obtain ⟨h1,h2,h3,h4⟩ := hp
  have e1 := delta_Oa x
  have e2 := delta_Ob x
  have e3 := delta_Oc x
  have e4 := delta_Od x
  refine ⟨by linarith only [he,delta_Ea x], ?_⟩
  unfold total at he ht e1 e2 e3 e4
  refine ⟨(hgap _ h.O.ab.left).resolve_left ?_,(hgap _ h.O.ab.right).resolve_left ?_,
    (hgap _ h.O.ac.right).resolve_left ?_,(hgap _ h.O.ad.right).resolve_left ?_⟩
  · linarith only [he,ht,e1,h1,hd,hi,hj]
  · linarith only [he,ht,e2,h2,hb,hc,hj]
  · linarith only [he,ht,e3,h3,ha,hc,hi]
  · linarith only [he,ht,e4,h4,ha,hb,hd]

end Quad

end
end Leech24.Switch
