import Leech24.VertexMass
import Leech24.GenericPoint

/-!
# Lexicographic optimality passes to every face
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

def Pull (s : Set Space) (w : Node → Space) :=
  ∀ p ∈ stdSimplex ℝ Node, ∀ b : Node → Space, ∀ r ∈ stdSimplex ℝ Node,
    (∀ j, r j ≠ 0 → b j ∈ s) → bary b r = bary w p → NoGain w p b r

theorem mass_sum {s : Set Space} [Fintype s] (hs : ∀ i, p i ≠ 0 → w i ∈ s) :
    ∑ z : s, mass w p z.val = ∑ i, p i := by
  simpa using mass_exchange hs (fun _ => (1:ℝ))

theorem Priority.pull {s : Set Space} [Fintype s] {u : s → ℝ}
    (h : Priority (fun i : s => i.val) x u) (hw : ∀ i, ∃ z : s, w i = z.val ∧ 0 < u z) :
    Pull s w := by
  intro p hp b r hr hb he z hz
  have hw' : ∀ i, p i ≠ 0 → w i ∈ s := by
    intro i _
    obtain ⟨a,ha,_⟩ := hw i
    exact ha.symm ▸ a.property
  by_cases hzs : z ∈ s
  · let d := fun a : s => mass b r a.val - mass w p a.val
    have h₁ : ∑ a, d a = 0 := by
      unfold d
      rw [Finset.sum_sub_distrib,mass_sum hb,mass_sum hw',hp.2,hr.2,sub_self]
    have h₂ : ∑ a, d a • a.val = 0 := by
      simp only [d,sub_smul,Finset.sum_sub_distrib]
      rw [mass_exchange hb (fun y => y),mass_exchange hw' (fun y => y)]
      exact sub_eq_zero.mpr he
    have hd (a : s) (ha : u a = 0) : 0 ≤ d a := by
      apply sub_nonneg.mpr
      rw [mass_zero (w := w) (p := p) (z := a.val) ?_]
      · exact mass_nonneg hr _
      intro i hi
      obtain ⟨c,hc,hh⟩ := hw i
      have he : c = a := Subtype.ext (hc.symm.trans hi)
      exact False.elim (hh.ne' ((congrArg u he).trans ha))
    exact sub_nonpos.mp (h.step h₁ h₂ hd ⟨z,hzs⟩ fun j hj => sub_eq_zero.mpr (hz j.val hj))
  · have h : mass b r z = 0 :=
      mass_zero fun j hj => by_contra fun hn => hzs (hj ▸ hb j hn)
    rw [h]; exact mass_nonneg hp _

theorem Pull.shifted {s t : Set Space} (h : Pull s w) (c : Space)
    (hs : ∀ z ∈ t, -c+z ∈ s) : Pull t (shift c w) := by
  intro p hp b r hr hb he z hz
  have ha : bary (shift (-c) b) r = bary w p := by
    rw [bary_shift _ _ hr,he,bary_shift c _ hp,neg_add_cancel_left]
  have hg := h p hp (shift (-c) b) r hr (fun j hj => hs _ (hb j hj)) ha (-c+z)
  have hx (y) : mass (shift (-c) b) r y = mass b r (c+y) := by
    rw [← mass_shift (-c) b r (c+y),neg_add_cancel_left]
  have hy (y) (hu : key y < key (-c+z)) : mass (shift (-c) b) r y = mass w p y := by
    have hh := (key_add_iff y (-c+z) c).mpr hu
    rw [add_neg_cancel_left] at hh
    rw [hx,hz _ hh,mass_shift]
  specialize hg hy
  rw [mass_shift] at hg
  simpa only [← mass_shift c w p (-c+z),add_neg_cancel_left] using hg

end
end Leech24.Tiling
