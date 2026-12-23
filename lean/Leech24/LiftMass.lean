import Leech24.ShortMass

/-!
# Two blocks with at least three and two hits determine the same coset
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

theorem mass_lift (h : Four U) (hf : m.Full U x) (hn : m.row U x ≠ 0)
    (he : a+b+x ∈ U) (ha : 3 ≤ m.mass U a) (hb : 2 ≤ m.mass U b) :
    ∃ s, m.p s+a ∈ U ∧ m.row U x = m.color (extend U x) s + m.color (extend U x) s := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (m.hits U a).card from lt_of_lt_of_le
    (by decide : 0 < 3) ha)
  obtain ⟨v,hv,t,ht,hvt⟩ := Finset.one_lt_card.mp (show 1 < (m.hits U b).card from hb)
  obtain ⟨y,hy,hyu,hyv⟩ := avoid_two (s := m.hits U a) ha u (u+(v+t))
  rw [m.hit] at hu hv ht hy
  have h₁ : u+v+x ∈ U := (rectangle_sums (y := u) (z := v) he (by rw [add_comm]; exact hu.1)
    (by rw [add_comm]; exact hv.1)).2.2
  have h₂ : u+y ∈ U := by
    have hh := U.add_mem hu.1 hy.1
    rw [add_add_add_comm,xx,add_zero] at hh
    exact hh
  have h₃ : v+t ∈ U := by
    have hh := U.add_mem hv.1 ht.1
    rw [add_add_add_comm,xx,add_zero] at hh
    exact hh
  have h₄ : u+y ≠ v+t := fun hh => hyv (rotate.mp hh).symm
  obtain ⟨s,hs,he'⟩ := m.diagnose h hf hn h₁ h₂ h₃ hyu.symm hvt h₄ hu.2 hv.2 hy.2 ht.2
  exact ⟨s,by rw [hs]; exact hy.1,he'⟩

end Model

end
end Leech24.Short
