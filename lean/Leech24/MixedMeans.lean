import Leech24.MixedStrict

/-!
# The marginal and joint moments of the 32 nearest lifts
-/
namespace Leech24.Mixed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Finset
variable {C : BCode} {O : Finset Ax} {ℓ i j : Ax} {x y : Space} {c d : Word} {z v : ZVec}

def average (A : BCode) (f : A → ℝ) := (∑ w, f w)/(Nat.card A:ℝ)

namespace Data

variable (h : Data C O ℓ i)
include h

theorem recovered : code h.N = C := by
  ext w
  rw [mem_code]
  constructor
  · rintro ⟨z,hz⟩
    have hd := h.exact_grid.coded_double ((mem_code.mpr ⟨z,hz⟩) : w ∈ code h.N) z
    rcases hz with hy|⟨y,hy,he⟩
    · exact ((gamma_iff h.toGolay).mp hy).1
    exact (h.double_out hy (by rwa [← he])).elim
  intro hw
  exact ⟨_,h.gamma_le (representative_mem h.toGolay ℓ ⟨w,hw⟩)⟩

theorem sum_spin : ∑ w : OnX C O, spin w.val ℓ = 0 := by
  let a := h.toMarked.full
  have ha : spin a.val ℓ = -1 := by
    have hb := bit_eq_one.mpr (h.full_bit h.inside)
    norm_num [spin,a,hb]
  let f (w : OnX C O) := spin w.val ℓ
  have he (w : OnX C O) : f (w+a) = -f w := by
    rw [show f (w+a) = spin (w.val+a.val) ℓ from rfl,spin_mul,ha,mul_neg_one]
  have hh : ∑ w : OnX C O, f (w+a) = ∑ w : OnX C O, f w := Equiv.sum_comp (Equiv.addRight a) f
  simp only [he,sum_neg_distrib] at hh
  change ∑ w : OnX C O, f w = 0
  linarith only [hh]

theorem product (w : OnX C O) : lift O i ℓ w.val ℓ * lift O i ℓ w.val i = 1/8 := by
  rw [h.left_coord,h.right_coord,div_mul_div_comm,spin_sq]
  norm_num

theorem moments :
    average (OnX C O) (fun w => lift O i ℓ w.val ℓ) = 0 ∧
    average (OnX C O) (fun w => lift O i ℓ w.val i) = 0 ∧
    average (OnX C O) (fun w => lift O i ℓ w.val ℓ * lift O i ℓ w.val i) = 1/8 := by
  have hs := h.outside_card
  have hc : Fintype.card (OnX C O) = 32 := by rwa [Nat.card_eq_fintype_card] at hs
  refine ⟨?_,?_,?_⟩
  · simp only [average,h.left_coord,← sum_div,h.sum_spin,zero_div]
  · simp only [average,h.right_coord,← sum_div,h.sum_spin,zero_div]
  norm_num [average,h.product,hs,hc]

end Data

end
end Leech24.Mixed
