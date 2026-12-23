import Leech24.AxisDeficit

/-!
# Budgeting the change on the remaining axes
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {K : ℝ}

open Real (sqrt)
variable {z u p : Space} {t : Ax → ℝ} {σ : ℝ}

namespace Deficit

theorem ner (h : Deficit t i σ) (j : Ax) : 0 ≤ t j + σ := by
  rcases eq_or_ne i j with he|he
  · rw [← he,h.first,neg_add_cancel]
  exact add_nonneg (h.nn.trans (h.others j he)) h.nn

theorem lower (h : Deficit t i σ) (j : Ax) :
    σ + (if j=i then -2*σ else 0) ≤ t j := by
  split
  · subst j; rw [h.first]; linarith
  rename_i he; rw [add_zero]
  exact h.others _ (Ne.symm he)

theorem total (h : Deficit t i σ) (he : ∑ j, t j = 24*μ) : 22*σ ≤ 24*μ := by
  have hh := sum_le_sum (s := univ) (fun j _ => h.lower j)
  rw [he,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    show Fintype.card Ax = 24 from Fintype.card_fin _,sum_ite_eq',if_pos (mem_univ _)] at hh
  push_cast at hh; linarith

theorem small (h : Deficit t i σ) (he : ∑ j, t j = 24*μ)
    (hu : μ < 1/40) : σ < 0.18^2 := by
  linarith only [h.total he,hu]

theorem spare (h : Deficit t i σ) (he : ∑ j, t j = 24*μ) (j : Ax) :
    21*σ + t j ≤ 24*μ := by
  by_cases hi : i = j
  · subst j; rw [h.first]
    linarith only [h.nn,h.total he]
  have hl (k : Ax) : σ + (if k=i then -2*σ else 0) +
      (if k=j then t j - σ else 0) ≤ t k := by
    by_cases hh : k = j
    · subst k; rw [if_neg (Ne.symm hi),if_pos rfl]; linarith
    rw [if_neg hh,add_zero]; exact h.lower _
  have hh := sum_le_sum (s := univ) (fun k _ => hl k)
  rw [he,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    show Fintype.card Ax = 24 from Fintype.card_fin _,sum_ite_eq',if_pos (mem_univ _),
    sum_ite_eq',if_pos (mem_univ _)] at hh
  push_cast at hh; linarith

end Deficit

end
end Leech24.Rigidity
