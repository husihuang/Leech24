import Leech24.SwitchSetup

/-!
# The switching lemma of Section 2.2

The first stage uses the total alone for the auxiliary quadruples.
In the second stage a positive auxiliary output would give back a
shallow quadruple by the inverse switch, contradicting the first stage.
-/
namespace Leech24.Switch
noncomputable section
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {a b c d : V} {g : ℝ}

namespace Quad
variable {x : Quad V}

variable {R : ℝ}

theorem apply_stage (hm : MinSq (L : Set V) 4) (hgap : Gap L g) (hr : R ≤ 8*g)
    (hs : stage L g R) {z : V}
    (hza : Bond L z a) (hzb : Bond L z b) (hzc : Bond L z c)
    (hab : Bond L a b) (hac : Bond L a c) (hbc : Bond L b c)
    (hz : -2*g < δ z) (hz' : δ z ≤ -g) (ha : g ≤ δ a) (hb : g ≤ δ b) (hc : g ≤ δ c)
    (ht : δ z + δ a + δ b + δ c < R-2*g) :
    aim (-δ z) g a b c := by
  let y := mk z a b c
  have h : Good L y := ⟨hza,hzb,hzc,hab,hac,hbc⟩
  have h' : shallow g y := ⟨hz,hz',ha,hb,hc⟩
  obtain ⟨he,ho⟩ := hs y h h' ht
  have hl : y.total < 6*g := lt_of_lt_of_le ht (by linarith)
  have tt := triangle hm h hgap h' hl he ho
  rw [show -y.total-4*g = -δ z-δ a-δ b-δ c-4*g by simp only [y,total]; ring] at tt
  exact tt

theorem oriented (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hg : 0 < g) (hgap : Gap L g) (hr : R ≤ 8*g) (hs : stage L g R)
    (h : Good L x) (hp : positive g x) (ht : x.total < R) (ho : star x) :
    obtuse x ∧ δ x.E.a ≤ -2*g ∧ positive g x.O := by
  obtain ⟨z,hz,he,hq⟩ := parity_representative hc h.ab.left
  have hn : δ z ≤ -g := (hgap _ hz).resolve_right (by unfold δ; linarith)
  obtain ⟨pa,pb,pc,pd⟩ := hp
  have za := short_pair hg hz hn h.ab.left he.symm pa
  have zb := short_pair hg hz hn h.ab.right (he.symm.trans h.ab.same) pb
  have zc := short_pair hg hz hn h.ac.right (he.symm.trans h.ac.same) pc
  have zd := short_pair hg hz hn h.ad.right (he.symm.trans h.ad.same) pd
  have ha : -δ z ≤ δ x.a := by linarith [za.sum_ge hm]
  have hb : -δ z ≤ δ x.b := by linarith [zb.sum_ge hm]
  have hc' : -δ z ≤ δ x.c := by linarith [zc.sum_ge hm]
  have hd : -δ z ≤ δ x.d := by linarith [zd.sum_ge hm]
  have hm' : 4*(-δ z) ≤ x.total := by unfold total; linarith
  have hh : -2*g < δ z := by linarith
  have ht' := ht.trans_le hr
  unfold total at ht
  have f1 := apply_stage hm hgap hr hs za zb zc h.ab h.ac h.bc hh hn pa pb pc (by linarith)
  have f2 := apply_stage hm hgap hr hs za zb zd h.ab h.ad h.bd hh hn pa pb pd (by linarith)
  have f3 := apply_stage hm hgap hr hs za zc zd h.ac h.ad h.cd hh hn pa pc pd (by linarith)
  have f4 := apply_stage hm hgap hr hs zb zc zd h.bc h.bd h.cd hh hn pb pc pd (by linarith)
  obtain ⟨hob,hlim⟩ := overlap hm h ht' ha hb hc' hd ho f1 f2 f3 f4
  exact ⟨hob,negative_and_positive hm h hgap ht' hm' ⟨pa,pb,pc,pd⟩ hlim⟩

theorem switch_stage (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hg : 0 < g) (hgap : Gap L g) (hr : R ≤ 8*g) (hs : stage L g R)
    (h : Good L x) (hp : positive g x) (ht : x.total < R) :
    switched g x := by
  obtain ⟨y,he,ht',hy,hy',hstar⟩ := orient h hp
  obtain ⟨_,h₁,h₂⟩ := oriented hm hc hg hgap hr hs hy hy' (ht'.trans_lt ht) hstar
  exact (switched_congr h he.symm).mpr (.inl ⟨.inl h₁,h₂⟩)

theorem final_stage (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hg : 0 < g) (hgap : Gap L g) : stage L g (8*g) :=
  second_stage hg fun _ h hp ht =>
    switch_stage hm hc hg hgap (by linarith : 6*g ≤ 8*g) (first_stage L g) h hp ht

/-- Exactly one group contains a deep line, independently of the signs. -/
theorem switching (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hg : 0 < g) (hgap : Gap L g) (h : Good L x) (hp : positive g x)
    (ht : x.total < 8*g) : switched g x :=
  switch_stage hm hc hg hgap le_rfl (final_stage hm hc hg hgap) h hp ht

/-- Oriented version with both depth bounds in (3) and the strict signs. -/
theorem switching_depth (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hg : 0 < g) (hgap : Gap L g) (h : Good L x) (hp : positive g x)
    (ht : x.total < 8*g) :
    ∃ y : Quad V, y.labels = x.labels ∧ y.total = x.total ∧ Good L y ∧
      positive g y ∧ obtuse y ∧ 2*g ≤ -δ y.E.a ∧ -δ y.E.a ≤ x.total/2 ∧ positive g y.O := by
  obtain ⟨y,he,ht',hy,hy',hstar⟩ := orient h hp
  obtain ⟨hob,h₁,h₂⟩ := oriented hm hc hg hgap le_rfl (final_stage hm hc hg hgap)
    hy hy' (ht'.trans_lt ht) hstar
  have hl := (hy.E.depth_bound hm).1
  rw [total_E,ht'] at hl
  exact ⟨y,he,ht',hy,hy',hob,by linarith,hl,h₂⟩

end Quad

end
end Leech24.Switch
