import Leech24.Coherence
import Leech24.NoFano

/-!
# Extending coherent orientations to a complete grid of edges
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

theorem fixed_neighbor (h₁ : m.ok (r-w)) (h₂ : m.ok (s-w)) (hr : m.ok r) (hs : m.ok s)
    (hw : m.ok w) (hh : m.p r = m.p s) : r = s := by
  rcases m.uniq hr hs hh with he|he
  · exact he
  exact False.elim (m.incompatible (m.nz hs) (m.nz hw)
    (by rw [he] at h₁; simpa [add_comm] using m.neg h₁) h₂)

variable [Fintype G]

theorem complete (h : Four U) (hf : m.Full U x) (hz : m.row U x = 0)
    (ha : m.p r+m.p w+x ∈ U) (hu : m.p r+m.p s ∈ U) (hv : m.p w+m.p k ∈ U)
    (hc : m.p r ∉ extend U x)
    (h₁ : m.ok (r-w)) (h₂ : m.ok (s-w)) (h₃ : m.ok (r-k))
    (hr : m.ok r) (hw : m.ok w) (hs : m.ok s) (hk : m.ok k) : m.ok (s-k) := by
  by_cases hu' : m.p r = m.p s
  · rwa [← m.fixed_neighbor h₁ h₂ hr hs hw hu']
  by_cases hv' : m.p w = m.p k
  · rwa [← m.fixed_neighbor (m.reverse h₁) (m.reverse h₃) hw hk hr hv']
  have hc' : m.p s ∉ extend U x := by
    intro hm
    exact hc ((shift_mem hm).mp (Or.inl hu))
  exact m.coherent h hf hz ha hu hv hc' hu' hv' h₁ h₂ h₃ hs hk

end Model

end
end Leech24.Short
