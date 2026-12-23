import Leech24.SignedBudget

/-!
# Three two-parameter tests for a single axis, Table C4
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

theorem Budget.test (h : Budget t σ) (hd : Deficit t i σ) (he : ∑ k, t k = 24*μ)
    (hne : i ≠ j) (c d : ℝ) :
    24*gain σ μ d + (gain σ (t j) c - gain σ (t j) d) - gain σ (-σ) d ≤ 4*σ := by
  let a := fun k => if k=i then (0:ℝ) else if k=j then c else d
  have hh := h a
  have hv (k : Ax) :
      gain σ (t k) (a k) = gain σ (t k) d +
      (if k=j then gain σ (t j) c - gain σ (t j) d else 0) -
      (if k=i then gain σ (-σ) d else 0) := by
    by_cases hi : k = i
    · subst k; rw [hd.first,if_neg hne,if_pos rfl,show a i = 0 from if_pos rfl]
      simp [gain]
    by_cases hj : k = j
    · subst k; rw [if_pos rfl,if_neg hi,show a j = c by simp [a,hi]]; ring
    simp [a,hi,hj]
  simp_rw [hv] at hh
  rw [sum_sub_distrib,sum_add_distrib,gain_total he,
    sum_ite_eq',if_pos (mem_univ _),sum_ite_eq',if_pos (mem_univ _)] at hh
  exact hh

theorem Budget.table (h : Budget t σ) (hd : Deficit t i σ) (he : ∑ k, t k = 24*μ)
    (hp : 0 < μ) (j : Ax) :
    t j ≤ 0.216 ∧ t j ≤ 0.092 + 5.6*μ ∧ t j ≤ 0.247 - 1.08*μ := by
  have hu := h.trace hd he hp
  by_cases hij : i = j
  · subst j; rw [hd.first]
    exact ⟨by linarith [hd.nn],by linarith [hd.nn],by linarith [hd.nn]⟩
  have hs := hd.spare he j
  have h1 := h.test hd he hij 0.192 0.0415
  have h2 := h.test hd he hij 0.164 0.020
  have h3 := h.test hd he hij 0.195 0.0452
  unfold gain at h1 h2 h3
  exact ⟨by linarith only [hp,hu,h1,hs],by linarith only [hp,hu,h2,hs],
    by linarith only [hp,hu,h3,hs]⟩

theorem EightBasis.table (h : EightBasis w b) (S : Strain T) (hu : S.μ < 1/40)
    (hc : DeformedCover T) (j : Ax) :
    changeQ T b j ≤ 0.216 ∧ changeQ T b j ≤ 0.092 + 5.6*S.μ ∧
    changeQ T b j ≤ 0.247 - 1.08*S.μ := by
  obtain ⟨i,σ,hd⟩ := h.deficit S hu hc
  exact (h.budget S hu hc hd).table hd (S.change_sum b) S.pos j

end
end Leech24.Rigidity
