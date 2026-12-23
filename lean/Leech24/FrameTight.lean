import Leech24.SignAverage

/-!
# Sharpening each column deviation to a strict bound of 0.185
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem price_mono {u v : ℝ} (hs : 0 ≤ s) (hb : s ≤ 1/100)
    (hu : 0 ≤ u) (hv : u ≤ v) : price s u ≤ price s v := by
  have hv' := hu.trans hv
  unfold price
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh : 0 ≤ u+v+v*u+2*s-s^2 := by nlinarith [mul_nonneg hu hv']
  linarith only [mul_nonneg (sub_nonneg.mpr hv) hh]

theorem price_test (hs : 0 ≤ s) (hb : s ≤ 1/100) :
    4*s < price s (185/1000) + 22*price s s := by
  have hx : 4*s^2/(101/100) ≤ price s s := by
    rw [price,show (s+s)^2 = 4*s^2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have he : 4*s < (185/1000+s)^2/(1185/1000) + 22*(4*s^2/(101/100)) := by
    rw [div_div_eq_mul_div,div_div_eq_mul_div]
    linarith only [hb,sq_nonneg (s-1/100)]
  unfold price
  rw [show (1:ℝ)+185/1000 = 1185/1000 by norm_num]
  exact he.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by norm_num)))

def tail (t : Ax → ℝ) (i : Fin 23) := t i.succ

theorem Prepared.tail_lower (a : Prepared f t s) (i : Fin 23) : s ≤ tail t i :=
  a.lower _ (Fin.succ_ne_zero _)

theorem Prepared.sum_price (a : Prepared f t s) :
    (∑ i, price s (tail t i)) ≤ 4*s := by
  have he := a.equation16
  rw [Fin.sum_univ_succ,a.first,show price s (-s) = 0 by simp [price],zero_add] at he
  exact he

theorem Prepared.tight (a : Prepared f t s) (i : Ax) : t i < 185/1000 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [a.first]; linarith [a.pos]
  by_contra! he
  have hm : price s (185/1000) ≤ price s (tail t j) := price_mono a.pos a.small (by norm_num) he
  let S := Finset.univ.erase j
  have hh : S.card = 22 := by simp [S,Finset.card_erase_of_mem]
  have hn : (∑ _i ∈ S, price s s) ≤ ∑ i ∈ S, price s (tail t i) :=
    Finset.sum_le_sum fun k _ => price_mono a.pos a.small a.pos (a.tail_lower k)
  rw [Finset.sum_const,hh,nsmul_eq_mul,Nat.cast_ofNat] at hn
  unfold S at hn
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)] at hn
  linarith only [a.sum_price,hm,hn,price_test a.pos a.small]

end
end Leech24.Extraction
