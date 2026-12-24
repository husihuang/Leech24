import Leech24.ChangeParity

/-!
# Exact criterion for missing order-three terms in the truncated count
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

def missing (p : ℕ) (B : ZVec) (t : ℕ) (keep : Choice → Prop) : Prop :=
  ∃ u, (touched u).card % 2 = t ∧ sq p B u ≤ cutoff p ∧ ¬keep u

/-- The retained changes have total degree at most two. These are the
ties of the exterior coordinates, one or two unit-cost changes and
a single cost-two change, with the prescribed parity. -/
def keep3 (B : ZVec) (u : Choice) : Prop := degreeB 3 B u ≤ 2

theorem all_one (ht : t ≤ 1)
    (hc : 42 ≤ Frame.energy B + 12*t*best (close 3 B) 3 1)
    (hq : Frame.energy B ≤ 28) (ha : many B 0 = 0) : ∀ i, radiusAt B i = 1 := by
  have hn : t = 1 := by
    by_contra h
    rw [show t = 0 by omega,mul_zero,zero_mul,add_zero] at hc
    omega
  rw [hn,mul_one] at hc
  intro i
  have hh : radiusAt B i ≠ 0 :=
    fun hi => (many_pos.mpr ⟨_,hi⟩).ne' ha
  have hu := best_le (close_bound 3 B) i
  unfold close at hu hc
  omega

theorem even_change (hr : ∀ i, radiusAt B i = 1) (u : Choice) : 2 ∣ degreeB 3 B u := by
  rw [degree_touched]
  apply dvd_sum
  intro i hi
  rcases cost_options hi 3 B with he | he
  · rw [he,close,hr]
  rw [he,far,hr];decide

theorem missing3 (hB : Reduced 3 B) (ht : t ≤ 1)
    (hc : 42 ≤ Frame.energy B + 12*t*best (close 3 B) 3 1) :
    missing 3 B t (keep3 B) ↔ Frame.energy B ≤ 28 ∧ 0 < many B 0 ∧ t = 1 := by
  constructor
  · rintro ⟨u,_,hu,hn⟩
    change Frame.energy B + 12*degreeB 3 B u ≤ 64 at hu
    unfold keep3 at hn
    have hq : Frame.energy B ≤ 28 := by omega
    refine ⟨hq,?_,?_⟩
    · by_contra! ha
      have he := all_one ht hc hq (by omega)
      have h₀ := even_change he u
      have h₂ : Frame.energy B = 24 := by simp [energy_radius,he,Ax]
      omega
    by_contra h
    rw [show t = 0 by omega,mul_zero,zero_mul,add_zero] at hc
    omega
  rintro ⟨hq,ha,rfl⟩
  obtain ⟨i,hi⟩ := many_pos.mp ha
  refine ⟨adjust B {i} false,by rw [touched_adjust,card_singleton],?_⟩
  have he : degreeB 3 B (adjust B {i} false) = 3 := by
    simp [degree_adjust hB,close,hi]
  change Frame.energy B + 12*degreeB 3 B _ ≤ 64 ∧ ¬degreeB 3 B _ ≤ 2
  rw [he]
  omega

end
end Leech24.Comparison
