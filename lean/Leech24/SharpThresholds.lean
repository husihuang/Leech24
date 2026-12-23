import Leech24.CycleComparison
import Leech24.CrossThreshold
import Leech24.FirstWitness

/-!
# The largest uniform constants for the smaller and larger radii in Table F1
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


variable {m : Fin r → Fin n → ℕ}

variable {V W : Tensor} {s t u : ℝ}

variable {d e : Space}

variable {A : Space →ₗ[ℝ] Space} {i₁ j₁ : Ax}

def SafeMin (H : Hole Standard.Λ (Fin r) (Fin n)) (s : ℝ) :=
  ∀ P d x, Equalizes H P d → relativeSize P ^ 2 ≤ s → Outer H x →
    ∃ a, radius H P d a ≤ distanceSq P d x

def SafeMax (H : Hole Standard.Λ (Fin r) (Fin n)) (s : ℝ) :=
  ∀ P d x, Equalizes H P d → relativeSize P ^ 2 ≤ s → Outer H x →
    ∀ a, radius H P d a ≤ distanceSq P d x

theorem below_mean {f : Fin r → ℝ} (t : ℝ) (he : (∑ a, uniform r a * f a) ≤ t) :
    ∃ a, f a ≤ t := by
  by_contra! h
  have hp : 0 < 1/(r:ℝ) := div_pos one_pos (len_pos _)
  have hh : (∑ a, uniform r a * t) < ∑ a, uniform r a * f a :=
    sum_lt_sum_of_nonempty univ_nonempty (fun a _ => mul_lt_mul_of_pos_left (h a) hp)
  rw [← sum_mul,(uniform_prob r).mass,one_mul] at hh
  exact hh.not_ge he

theorem Family.sharp_min (h : Family r n) (hg : IsGram H.y) (hx : Level H x 1) :
    IsGreatest {s | SafeMin H s} (allowance n (uniform r) ^ 2) := by
  have ht := uniform_prob r
  constructor
  · intro P d y hd hs hy
    have ha := le_of_sq_le_sq hs (h.allowance_pos ht).le
    exact below_mean _ (h.all_levels hg ht hd ha hy).1
  intro s hs
  by_contra! hu
  obtain ⟨P,d,u,hd,hP,hl,he⟩ := h.enter hg ht hx hu
  obtain ⟨a,ha⟩ := hs P d x hd hl.le hx.1
  have heq (b) := hP.equal_radii h hg hx d b a
  simp only [heq,← sum_mul,ht.mass,one_mul] at he
  exact he.not_ge ha

theorem Family.sharp_max (h : Family r n) (hg : IsGram H.y) (hx : Level H x 1) (a : Fin r) :
    IsGreatest {s | SafeMax H s} (allowance n (atom a) ^ 2) := by
  have ht := atom_prob a
  constructor
  · intro P d y hd hs hy b
    have hb : allowance n (atom a) ^ 2 = allowance n (atom b) ^ 2 := by
      rw [h.allowance_sq ht,h.allowance_sq (atom_prob b),atom_sq,atom_sq]
    have ha := le_of_sq_le_sq (hs.trans hb.le) (h.allowance_pos (atom_prob b)).le
    exact (h.all_cycles hg hd ha hy).1
  intro s hs
  by_contra! hu
  obtain ⟨P,d,u,hd,hP,hl,he⟩ := h.enter hg ht hx hu
  have ha := hs P d x hd hl.le hx.1 a
  simp [atom,ite_mul] at he
  exact he.not_ge ha

theorem sharp7 : IsGreatest {s | SafeMin hole7.hole s} (12/2923) ∧
    IsGreatest {s | SafeMax hole7.hole s} (24/6035) := by
  have ht := (constants7 0).2.2.2.2
  rw [← ht.1,← ht.2]
  exact ⟨shape7.sharp_min hole7.metric level7,shape7.sharp_max hole7.metric level7 0⟩

theorem sharp9 : IsGreatest {s | SafeMin hole9.hole s} (24/12947) ∧
    IsGreatest {s | SafeMax hole9.hole s} (24/13163) := by
  have ht := (constants9 0).2.2.2.2
  rw [← ht.1,← ht.2]
  exact ⟨shape9.sharp_min hole9.metric level9,shape9.sharp_max hole9.metric level9 0⟩

theorem sharp25 : IsGreatest {s | SafeMin hole25.hole s} (24/519467) ∧
    IsGreatest {s | SafeMax hole25.hole s} (24/519467) := by
  have ht := (constants25 0).2.2.2.2
  constructor
  · rw [← ht.1]
    exact shape25.sharp_min hole25.metric level25
  rw [← ht.2]
  exact shape25.sharp_max hole25.metric level25 0

end
end Leech24.ExteriorBounds
