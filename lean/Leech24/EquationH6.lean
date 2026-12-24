import Leech24.SharedWeight

/-!
# The radial identity on every intermediate lattice in (H6)
-/
namespace Leech24.Selection
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {L E : Submodule ℤ Space} {v w x y : Space}

variable [DiscreteTopology L]
variable {X : Type*} [AddCommGroup X]

def cost (F : ℝ → ℝ) (L : Submodule ℤ Space) (v : Space) :=
  if SameClass L v 0 then 0 else 2*F (q (pick L v))

theorem radial_rows (F : ℝ → ℝ) (hv : v ∈ L) :
    HasSum (fun z : twice L => shared L (z.val + v)*F (q (z.val + v))) (cost F L v) ∧
    HasSum (fun z : twice L => mark L (z.val + v)*F (q (z.val + v))) (cost F L v) := by
  unfold cost
  split
  next h =>
    have hh (z : twice L) : SameClass L (z.val+v) 0 :=
      SameClass.trans (same_iff.mpr (by rw [add_sub_cancel_right];exact z.property)) h
    constructor <;> apply hasSum_zero.congr_fun <;> intro z
    · rw [shared_zero (hh z),zero_mul]
    rw [mark_zero (hh z),zero_mul]
  next hn =>
    obtain ⟨ha,hb⟩ := radial_class hv hn F
    exact ⟨(translateClass hv).hasSum_iff.mpr ha,(translateClass hv).hasSum_iff.mpr hb⟩

theorem radial_quotient [Fintype X] (p : Projection (twice L) E X) (h₂ : E ≤ L) (F : ℝ → ℝ) :
    HasSum (fun v : E => shared L v.val * F (q v.val)) (∑ i, cost F L (p.rep i)) ∧
    HasSum (fun v : E => mark L v.val * F (q v.val)) (∑ i, cost F L (p.rep i)) := by
  constructor
  · rw [← Complex.hasSum_ofReal,Complex.ofReal_sum]
    exact p.transversal.sum (f := fun v => ((shared L v * F (q v):ℝ):ℂ))
      (s := fun i => (cost F L (p.rep i):ℂ)) fun i =>
      Complex.hasSum_ofReal.mpr (radial_rows F (h₂ (p.rep_mem i))).1
  rw [← Complex.hasSum_ofReal,Complex.ofReal_sum]
  exact p.transversal.sum (f := fun v => ((mark L v * F (q v):ℝ):ℂ))
    (s := fun i => (cost F L (p.rep i):ℂ)) fun i =>
    Complex.hasSum_ofReal.mpr (radial_rows F (h₂ (p.rep_mem i))).2

variable [IsZLattice ℝ L]
theorem equation_H6 (h₁ : twice L ≤ E) (h₂ : E ≤ L) {j : ℕ} (hj : j ≤ 24)
    (hindex : E.toAddSubgroup.relIndex L.toAddSubgroup = 2 ^ j) (F : ℝ → ℝ) :
    (∑' v : E, shared L v.val * F (q v.val)) = ∑' v : E, mark L v.val * F (q v.val) ∧
    (Summable fun v : E => shared L v.val * F (q v.val)) ∧
    (Summable fun v : E => mark L v.val * F (q v.val)) := by
  have hc : Nat.card (Projection.Quot (twice L) E) = 2 ^ (24-j) := by
    have ht := intermediate_index h₁ h₂ hindex (by simpa [Space,Ax] using hj)
    rw [show finrank ℝ Space = 24 by simp [Space,Ax]] at ht
    exact ht
  letI : Finite (Projection.Quot (twice L) E) :=
    Nat.finite_of_card_ne_zero (hc.symm ▸ pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))
  letI : Fintype (Projection.Quot (twice L) E) := Fintype.ofFinite _
  obtain ⟨hs,hm⟩ := radial_quotient (Projection.canonical h₁) h₂ F
  exact ⟨hs.tsum_eq.trans hm.tsum_eq.symm,hs.summable,hm.summable⟩

theorem shared_total (h₁ : twice L ≤ E) (h₂ : E ≤ L) {j : ℕ} (hj : j ≤ 24)
    (hindex : E.toAddSubgroup.relIndex L.toAddSubgroup = 2 ^ j) :
    HasSum (fun v : E => shared L v.val) (2 * ((2:ℝ)^(24-j)-1)) := by
  have hh := equation_H6 h₁ h₂ hj hindex (fun _ => 1)
  simp only [mul_one] at hh
  rw [← (equation1 h₁ h₂ hj hindex).tsum_eq,← hh.1]
  exact hh.2.1.hasSum

end
end Leech24.Selection
