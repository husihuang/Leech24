import Leech24.MissingPoint

/-!
# Three heavy translates in a line give three full cosets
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

theorem gaps_sum (h : m.Base V) (hx : m.Gap V x) (hy : m.Gap V y)
    (hz : m.Gap V z) (he : x+y+z ∈ V) : x+y = z := by
  let u := x+y+z
  by_contra hn
  have hu : u ≠ 0 := zero_iff.not.mpr hn
  obtain ⟨v,hv,hv',hvu⟩ := avoid_two (s := points V) (by rw [h.four]; decide) 0 u
  rw [mem_points] at hv
  have h₁ : x+u+(y+u) = z+u := by
    rw [add_add_add_comm,xx,add_zero]
    unfold u
    rw [ext_left]
  have h₂ := V.add_mem he hv
  have h₃ : u+v ≠ 0 := zero_iff.not.mpr hvu.symm
  exact m.no_fano (hx.rest he hu) (hy.rest he hu) (h.short hv hv')
    (by rw [h₁]; exact hz.rest he hu)
    (by rw [add_assoc]; exact hx.rest h₂ h₃)
    (by rw [add_assoc]; exact hy.rest h₂ h₃)
    (by rw [h₁,add_assoc]; exact hz.rest h₂ h₃)

theorem rich_of_heavy (h : m.Base V) (ha : m.heavy V a) (hb : m.heavy V b)
    (hc : m.heavy V (a+b)) : ∃ U, m.Rich U V := by
  obtain ⟨x,hx,gx⟩ := h.gap ha
  obtain ⟨y,hy,gy⟩ := h.gap hb
  obtain ⟨z,hz,gz⟩ := h.gap hc
  have hs : x+y+(a+b) ∈ V := by rw [add_add_add_comm]; exact V.add_mem hx hy
  have he : x+y+z ∈ V := by
    have ht := V.add_mem hs hz
    rw [add_add_add_comm,xx,add_zero] at ht
    exact ht
  have hh := m.gaps_sum h gx gy gz he
  subst z
  have nz {t u : G} (ht : t+u ∈ V) (hu : m.heavy V u) : t ≠ 0 := by
    rintro rfl
    exact hu.1 (by simpa using ht)
  refine ⟨plane x y,plane_four (nz hx ha) (nz hy hb) (zero_iff.not.mp (nz hs hc)),h.four,?_,?_⟩
  · intro t ht
    rcases mem_plane.mp ht with rfl|rfl|rfl|rfl
    · exact fun h0 => m.s_ne h0 rfl
    · exact gx.miss
    · exact gy.miss
    exact gz.miss
  intro u hu hn t ht
  have hi : m.S (t+u+u) := by
    rcases mem_plane.mp ht with e|e|e|e <;> rw [e]
    · rw [zero_add]; exact h.short hu hn
    · exact gx.rest hu hn
    · exact gy.rest hu hn
    exact gz.rest hu hn
  rwa [right] at hi

end Model

end
end Leech24.Short
