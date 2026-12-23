import Leech24.RootEquality

/-!
# The distinguished cyclic coset and the surrounding half-space
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {C : BCode} {h : Golay C} {p x y z c : Space} {l : List Space} {n : ℕ}

theorem difference_common (h : Golay C) (he : y-c ∈ h.lattice)
    (hy : q y = 2) (hc : q c = 2) : y-c ∈ common h.lattice c := by
  obtain ⟨j,hj⟩ := even_lattice h _ he
  refine common_mem.mpr ⟨he,-j,?_⟩
  rw [q_sub_comm,q_sub] at hj
  rw [inner_sub_right,real_inner_self_eq_norm_sq,← q,Int.cast_neg]
  linarith

theorem Lift.distinguished (a : Lift h.lattice c n x) (e : Primitive h.lattice c n)
    (hy : q y = 2) (he : y-c ∈ h.lattice) :
    ⟪x,y⟫ = 1 ∨ ⟪x,y⟫ = 1-n := by
  have ht : y-(1:ℤ) • c ∈ common h.lattice c := by
    rw [one_smul]; exact difference_common h he hy e.norm
  obtain ⟨r,hr⟩ := a.value ht
  rw [Int.cast_one] at hr
  have hm : y ∈ neighbor h.lattice c := neighbor_mem.mpr ⟨1,ht⟩
  obtain ⟨hl,hu⟩ := a.bound y hm hy
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by have := e.len; omega)
  have h₁ : r < 1 := by
    by_contra! hh
    have hh' : (1:ℝ) ≤ r := by exact_mod_cast hh
    nlinarith
  have h₂ : -2 < r := by
    by_contra! hh
    have hh' : (r:ℝ) ≤ -2 := by exact_mod_cast hh
    nlinarith
  interval_cases r <;> norm_num at hr <;> first | left; linarith | right; linarith

theorem Diagram.layer (d : Diagram h p l) (hz : z ∈ l) (hy : y ∈ l) :
    (y-mid l) - (z-mid l) ∈ h.lattice := by
  rw [sub_sub_sub_cancel_right]
  exact contact_difference (d.short.adm y hy) (d.short.adm z hz)

theorem Diagram.side (d : Diagram h p l) (hz : z ∈ l) (a : Lift h.lattice (z-mid l) l.length x)
    [DiscreteTopology (neighbor h.lattice (z-mid l))]
    (hy : y ∈ roots (neighbor h.lattice (z-mid l)))
    (he : ⟪x,y⟫ = 1 ∨ ⟪x,y⟫ = 1-l.length) : 0 ≤ ⟪y,mid l⟫ := by
  obtain ⟨hy,hq⟩ := root_mem.mp hy
  have hh : y-(z-mid l) ∈ h.lattice := by
    rcases he with he|he
    · exact a.one (d.primitive hz) hy (j := 0) (by simpa)
    exact a.one (d.primitive hz) hy (j := -1) (by push_cast; linarith)
  have hv : y + mid l ∈ offsets h.lattice p := by
    change p-(y+mid l) ∈ h.lattice
    convert h.lattice.sub_mem (contacts_mem.mp (d.short.adm _ hz)).1 hh using 1
    abel
  have ht := offset_min d.hp hv
  rw [q_add,hq,d.norm,excess] at ht
  linarith

end
end Leech24.Cover
