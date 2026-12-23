import Leech24.FrameTrace

/-!
# Trace bounds on prescribed subintervals and the centered second moment
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {r d U T : ℝ}

theorem Prepared.trace_cap (a : Prepared f t s) (hd : s ≤ d) (hd' : d ≤ 1/100)
    (hu : 0 < U) (hu' : U ≤ 1)
    (h : 4*d*(23+U+d) < (U+24*d)^2) : tr t < U := by
  by_contra! he
  have hx : 0 ≤ 92-44*U-572*(d+s) := by linarith only [hu',hd,hd']
  have hy : 0 ≤ tr t+U+44*s := by linarith only [he,hu,a.pos]

  linarith only [a.trace_sq,h,mul_nonneg (sub_nonneg.mpr he) hy,mul_nonneg (sub_nonneg.mpr hd) hx]

theorem Prepared.trace_global (a : Prepared f t s) : tr t < 735/1000 :=
  a.trace_cap a.small le_rfl (by norm_num) (by norm_num) (by norm_num)

theorem Prepared.squares_sum (a : Prepared f t s) (u v : ℝ) :
    (∑ i, (u*tail t i + v)^2) =
      u^2*(sqs t-s^2) + 2*u*v*(tr t+s) + 23*v^2 := by
  have he (i : Fin 23) : (u*tail t i + v)^2 = u^2*(tail t i)^2 + 2*u*v*tail t i + v^2 := by ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,a.sqs_eq,a.trace_eq,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem Prepared.variance (a : Prepared f t s) (u v : ℝ) :
    u^2*(sqs t-s^2-(tr t+s)^2/23) ≤ ∑ i, (u*tail t i+v)^2 := by
  rw [a.squares_sum]
  linarith only [sq_nonneg (u*(tr t+s)+23*v)]

theorem Prepared.var_pos (a : Prepared f t s) :
    0 ≤ sqs t-s^2-(tr t+s)^2/23 := by
  have ht := Finset.sum_nonneg (s := Finset.univ) fun i =>
    fun _ => sq_nonneg (1*tail t i - (tr t+s)/23)
  simp only [sub_eq_add_neg] at ht
  rw [a.squares_sum] at ht
  linarith only [ht]

end
end Leech24.Extraction
