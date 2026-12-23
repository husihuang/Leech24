import Leech24.FlexibleSigns
import Leech24.GramTrace

/-!
# Averaging signs over the enlarged feasible box
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem Prepared.width (a : Prepared f t s) (i : Ax) : 0 ≤ t i+s := by
  by_cases hi : i = 0
  · rw [hi,a.first,neg_add_cancel]
  linarith [a.pos,a.lower i hi]

theorem Prepared.dev (a : Prepared f t s) : devDiag (synth f) = t := by
  funext i
  rw [devDiag,synth_basis,a.norm]
  ring

theorem Prepared.den (a : Prepared f t s) (i : Ax) : 0 < 1+t i := by
  by_cases hi : i = 0
  · rw [hi,a.first]; linarith [a.small]
  linarith [a.lower i hi,a.pos]

theorem Prepared.equation16 (a : Prepared f t s) :
    ∑ i, price s (t i) ≤ 4*room s := by
  let y (i : Ax) := ((t i+s)/(1+t i)) • f i
  have hq (i) : q (y i) = price s (t i) := by
    unfold price y
    rw [q_smul,a.norm]
    have hh := (a.den i).ne'
    field_simp
  obtain ⟨ε,hε,hv⟩ := choose_signs y Finset.univ
  simp_rw [hq] at hv
  obtain ⟨p,hp,he⟩ := a.signs ε hε
  let z := ∑ i, ε i • y i
  have ht : 2*⟪p,z⟫ = ∑ i, price s (t i) := by
    rw [show z = ∑ i, ε i • y i by rfl,inner_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (ε i)^2 = 1 := by rw [← sq_abs,hε,one_pow]
    unfold y price
    rw [real_inner_smul_right,real_inner_smul_right,mul_left_comm,mul_left_comm (2:ℝ),he]
    calc
      _ = (ε i)^2 * ((t i+s)^2/(1+t i)) := by ring
      _ = _ := by rw [hi,one_mul]
  have hu := q_nonneg ((2:ℝ) • p-z)
  rw [q_sub,q_smul,real_inner_smul_left] at hu
  change q z ≤ _ at hv
  linarith only [hv,hp,hu,ht]

theorem price_test (hs : 0 ≤ s) (hb : s ≤ 1/100) :
    4*room s < price s (185/1000) + 22*price s s := by
  have hx : 4*s^2/(101/100) ≤ price s s := by
    rw [price,show (s+s)^2 = 4*s^2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have he : 4*room s < (185/1000+s)^2/(1185/1000) + 22*(4*s^2/(101/100)) := by
    rw [div_div_eq_mul_div,div_div_eq_mul_div]
    unfold room
    linarith only [hb,sq_nonneg (s-1/100)]
  unfold price
  rw [show (1:ℝ)+185/1000 = 1185/1000 by norm_num]
  exact he.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by norm_num)))

theorem Prepared.tail_lower (a : Prepared f t s) (i : Fin 23) : s ≤ tail t i :=
  a.lower _ (Fin.succ_ne_zero _)

theorem Prepared.sum_price (a : Prepared f t s) :
    (∑ i, price s (tail t i)) ≤ 4*room s := by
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
end Leech24.Extraction.Flexible
