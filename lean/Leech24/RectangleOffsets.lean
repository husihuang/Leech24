import Leech24.AlignedCycle

/-!
# Reading a rectangular sum from its binary offsets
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

theorem offsets (hr : m.p r+m.p w = a) (hu : m.p r+m.p s = u) (hv : m.p w+m.p k = v) :
    m.p s+m.p w = a+u ∧ m.p r+m.p k = a+v ∧ m.p s+m.p k = a+u+v := by
  rw [← hr,← hu,← hv,pair_cancel,add_comm (m.p w) (m.p s),add_assoc, left,add_assoc,left]
  exact ⟨rfl,rfl,rfl⟩

theorem align (ha : m.p r+m.p w ∈ V) (hu : m.p r+m.p s ∈ V) (hv : m.p w+m.p k ∈ V)
    (h₁ : m.ok (r-w)) (h₂ : m.ok (s-w)) (h₃ : m.ok (r-k)) :
    m.Aligned V r s w k := by
  obtain ⟨i,j,l⟩ := m.offsets (r := r) (w := w) (s := s) (k := k) rfl rfl rfl
  exact ⟨ha,i.symm ▸ V.add_mem ha hu,j.symm ▸ V.add_mem ha hv,
    l.symm ▸ V.add_mem (V.add_mem ha hu) hv,h₁,h₂,h₃⟩

variable [Fintype G]

theorem cycle_row (h : Four U) (ha : m.p r+m.p w+x ∈ U)
    (hu : m.p r+m.p s ∈ U) (hv : m.p w+m.p k ∈ U) (hu' : m.p r ≠ m.p s)
    (hv' : m.p w ≠ m.p k) (he : m.p r+m.p s ≠ m.p w+m.p k) :
    m.cycle (extend U x) r s w k = m.row U x := by
  obtain ⟨i,j,l⟩ := m.offsets (r := r) (w := w) (s := s) (k := k) rfl rfl rfl
  rw [cycle,i,j,l]
  exact m.row_rect h ha hu hv (zero_iff.not.mpr hu') (zero_iff.not.mpr hv') he

omit [Fintype G] in
theorem cycle_zero (ha : m.p r+m.p w ∈ V) (hu : m.p r+m.p s ∈ V)
    (he : m.p r+m.p s = m.p w+m.p k) : m.cycle V r s w k = 0 := by
  obtain ⟨i,j,l⟩ := m.offsets (r := r) (w := w) (s := s) (k := k) rfl rfl rfl
  rw [cycle,i,j,l,← he]
  exact m.zero_rect ha hu

end Model

end
end Leech24.Short
