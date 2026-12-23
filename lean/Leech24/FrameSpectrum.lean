import Leech24.Synthesis

/-!
# A lower spectral bound valid down to the zero gap
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

def charge (t : Ax → ℝ) (x : Space) (i j : Ax) :=
  (t i * |x i| * |x j| + |x i| * (t j * |x j|))/2

theorem charge_sum (t : Ax → ℝ) (x : Space) :
    (∑ i, ∑ j, charge t x i j) = signedTotal t x * total x := by
  simp only [charge,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  unfold signedTotal total
  ring

theorem Prepared.entry_lower (a : Prepared f t s) (x : Space) (i j : Ax) :
    (if i = j then (1-2*s)*(x i)^2 else 0) - charge t x i j ≤
      x i*x j*⟪f i,f j⟫ := by
  by_cases he : i = j
  · subst j
    rw [if_pos rfl,real_inner_self_eq_norm_sq,← q,a.norm,charge]
    have hh := congrArg (fun z : ℝ => t i*z) (sq_abs (x i))
    linarith only [hh,mul_nonneg (a.width i) (sq_nonneg (x i))]
  rw [if_neg he,charge]
  have hh := neg_le_abs (x i*x j*⟪f i,f j⟫)
  rw [abs_mul,abs_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (a.pair i j he) (by positivity : 0 ≤ |x i| * |x j|)]

theorem Prepared.spectral (a : Prepared f t s) (x : Space) :
    (1/2-s)*q x ≤ q (synth f x) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => a.entry_lower x i j
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    charge_sum,← Finset.mul_sum,← q_coord,← q_sum] at he
  rw [← synth_apply] at he
  linarith only [he,a.project x]

theorem Prepared.inj (a : Prepared f t s) : Function.Injective (synth f) := by
  intro x y he
  by_contra hn
  have hh := a.spectral (x-y)
  rw [map_sub,he,sub_self,q_zero] at hh
  exact (not_lt.mpr hh) (mul_pos (by linarith [a.small]) (q_pos (sub_ne_zero.mpr hn)))

def Prepared.map (a : Prepared f t s) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofInjectiveEndo (synth f) a.inj).toContinuousLinearEquiv

theorem Prepared.map_apply (a : Prepared f t s) (x : Space) :
    a.map x = synth f x := rfl

end
end Leech24.Extraction
