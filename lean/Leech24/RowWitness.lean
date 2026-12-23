import Leech24.NonzeroRow

/-!
# Recovering a binary coset from four distinct edge labels
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A] [Binary G]
variable {U V : AddSubgroup G}
variable {x y z t u v a b : G} {r s w h k : A}

namespace Model
variable (m : Model A G)
variable [Fintype G]

theorem diagnose (h : Four U) (hf : m.Full U x) (hn : m.row U x ≠ 0)
    (ha : a+b+x ∈ U) (hu : a+y ∈ U) (hv : b+z ∈ U) (hu' : a ≠ y) (hv' : b ≠ z)
    (he : a+y ≠ b+z) (sa : m.S a) (sb : m.S b) (sy : m.S y) (sz : m.S z) :
    ∃ s, m.p s = y ∧ m.row U x = m.color (extend U x) s + m.color (extend U x) s := by
  obtain ⟨h₁,h₂,h₃⟩ := rectangle_sums ha hu hv
  obtain ⟨r,hr,rfl⟩ := sa
  obtain ⟨w,hw,rfl,hrw⟩ := m.orient hr sb (hf ha)
  obtain ⟨s,hs,rfl,hws⟩ := m.orient hw sy (by rw [add_comm]; exact hf h₁)
  obtain ⟨k,hk,rfl,hrk⟩ := m.orient hr sz (hf h₂)
  have hm := m.align (V := extend U x) (Or.inr ha) (Or.inl hu) (Or.inl hv) hrw
    (m.reverse hws) hrk
  have hc := m.cycle_row h ha hu hv hu' hv' he
  rcases m.line hs hk (hf h₃) with H|H
  · exact False.elim (hn (hc.symm.trans (hm.minus H)))
  exact ⟨s,rfl,hc.symm.trans (hm.plus H)⟩

end Model

end
end Leech24.Short
