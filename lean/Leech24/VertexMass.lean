import Leech24.OpenHull
import Leech24.LexMaximum

/-!
# Comparing two barycentric distributions at the first site of disagreement
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

def mass (w : Node → Space) (p : Nodes) (z : Space) :=
  ∑ k, if w k = z then p k else 0

def bary (w : Node → Space) (p : Nodes) := ∑ k, p k • w k

def shift (c : Space) (w : Node → Space) : Node → Space := fun k => c + w k

def NoGain (w : Node → Space) (p : Nodes) (b : Node → Space) (r : Nodes) :=
  ∀ z, (∀ y, key y < key z → mass b r y = mass w p y) → mass b r z ≤ mass w p z

theorem mass_nonneg (hp : p ∈ stdSimplex ℝ Node) (z : Space) : 0 ≤ mass w p z := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact hp.1 i
  · exact le_rfl

theorem mass_zero (h : ∀ k, w k = z → p k = 0) : mass w p z = 0 := by
  exact Finset.sum_eq_zero fun k _ => by split <;> simp_all

theorem mass_out (h : z ∉ range w) : mass w p z = 0 :=
  mass_zero fun i hi => False.elim (h ⟨i,hi⟩)

theorem mass_at (hw : Function.Injective w) (p : Nodes) (i : Node) :
    mass w p (w i) = p i := by
  simp [mass,hw.eq_iff]

theorem mass_shift (c : Space) (w : Node → Space) (p : Nodes) (z : Space) :
    mass (shift c w) p (c+z) = mass w p z := by simp [mass,shift]

theorem bary_shift (c : Space) (w : Node → Space) (hp : p ∈ stdSimplex ℝ Node) :
    bary (shift c w) p = c + bary w p := by
  simp only [bary,shift,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hp.2,one_smul]

theorem mass_eq (h₁ : NoGain w p b r) (h₂ : NoGain b r w p) :
    mass w p = mass b r := by
  let D := {y | mass w p y ≠ mass b r y}
  have hd : D.Finite := ((finite_range w).union (finite_range b)).subset (by
    intro y hy
    by_contra hn
    rw [mem_union,not_or] at hn
    exact hy ((mass_out hn.1).trans (mass_out hn.2).symm))
  by_contra hn
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  obtain ⟨z,hz,hm⟩ := hd.toFinset.exists_min_image key ⟨a,hd.mem_toFinset.mpr ha⟩
  have he y (hlt : key y < key z) : mass w p y = mass b r y :=
    by_contra fun h => (not_le.mpr hlt) (hm _ (hd.mem_toFinset.mpr h))
  exact (hd.mem_toFinset.mp hz) (le_antisymm (h₂ z he) (h₁ z fun y hy => (he y hy).symm))

theorem mass_exchange {s : Set Space} [Fintype s] (hs : ∀ k, p k ≠ 0 → w k ∈ s)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : Space → E) :
    ∑ z : s, mass w p z.val • f z.val = ∑ k, p k • f (w k) := by
  simp only [mass,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : p k = 0
  · simp [hk]
  let a : s := ⟨w k,hs k hk⟩
  rw [Finset.sum_eq_single a]
  · rw [if_pos (show w k = a.val from rfl)]
  · intro z _ hz
    rw [if_neg (show w k ≠ z.val from fun he => hz (Subtype.ext he.symm)),zero_smul]
  · simp

end
end Leech24.Tiling
