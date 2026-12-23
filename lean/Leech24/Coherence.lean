import Leech24.BalancedSquare

/-!
# Vanishing of the block sum forces coherent orientations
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

def Full (U : AddSubgroup G) (x : G) := ∀ {t}, t+x ∈ U → m.S t

theorem Full.base {m : Model A G} (h : m.Full U x) : m.S x :=
  h (by rw [xx]; exact U.zero_mem)

omit [Binary G] in
theorem Full.outside {m : Model A G} (h : m.Full U x) : x ∉ U :=
  fun he => m.s_ne (h (t := 0) (by simpa using he)) rfl

theorem rectangle_sums (ha : a+b+x ∈ U) (hu : a+y ∈ U) (hv : b+z ∈ U) :
    y+b+x ∈ U ∧ a+z+x ∈ U ∧ y+z+x ∈ U := by
  have h₁ : y+b+x ∈ U := by
    have h := U.add_mem ha hu
    rw [add_assoc a b x,pair_cancel,add_comm _ y,← add_assoc] at h
    exact h
  have h₂ (t : G) (hh : t+b+x ∈ U) : t+z+x ∈ U := by
    have h := U.add_mem hh hv
    rw [add_right_comm t b x,add_assoc (t+x),left,add_right_comm] at h
    exact h
  exact ⟨h₁,h₂ a ha,h₂ y h₁⟩

variable [Fintype G]

theorem coherent (h : Four U) (hf : m.Full U x) (hz : m.row U x = 0)
    (ha : m.p r+m.p w+x ∈ U) (hu : m.p r+m.p s ∈ U) (hv : m.p w+m.p k ∈ U)
    (hc : m.p s ∉ extend U x) (hu' : m.p r ≠ m.p s) (hv' : m.p w ≠ m.p k)
    (h₁ : m.ok (r-w)) (h₂ : m.ok (s-w)) (h₃ : m.ok (r-k)) (hs : m.ok s) (hk : m.ok k) :
    m.ok (s-k) := by
  have he := m.align (V := extend U x) (Or.inr ha) (Or.inl hu) (Or.inl hv) h₁ h₂ h₃
  rcases m.line hs hk (hf (rectangle_sums ha hu hv).2.2) with ht|ht
  · exact ht
  apply False.elim
  apply hc
  rw [← m.even_zero,← he.plus ht]
  by_cases hd : m.p r+m.p s = m.p w+m.p k
  · exact m.cycle_zero he.a (Or.inl hu) hd
  exact (m.cycle_row h ha hu hv hu' hv' hd).trans hz

end Model

end
end Leech24.Short
