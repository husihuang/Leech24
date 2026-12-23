import Leech24.HingeTangents

/-!
# Positive mass, negative moments, and the variance upper bound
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

variable {l u c X Y p r₀ : ℝ}

def specPow (d : Ax → ℝ) (n : ℕ) := ∑ i, d i ^ n
def posMass (d : Ax → ℝ) := ∑ i, posPart (d i)
def negPower (d : Ax → ℝ) (n : ℕ) := ∑ i, negPart (d i) ^ n
def posPower (d : Ax → ℝ) (n : ℕ) := ∑ i, posPart (d i) ^ n
def varD (d : Ax → ℝ) := specPow d 2 / 312
def pairSq (K : ℝ) := K^2 + (34.6-K)^2
def ceilingV (K : ℝ) := (pairSq K + 82)/312

theorem spec_split (d : Ax → ℝ) (n : ℕ) (hn : 0 < n) :
    specPow d n = posPower d n + (-1)^n * negPower d n := by
  unfold specPow posPower negPower
  rw [Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => split_power _ _ hn

theorem var_nonneg (d : Ax → ℝ) : 0 ≤ varD d :=
  div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (by norm_num)

theorem caps.mass (h : caps d) (hd : ∑ i, d i = 0) : posMass d ≤ 34.6 := by
  have hh := h.majorize hd (K := 34.4) (fun i => (h.single i).le)
    posPart (fun i => if 0 ≤ d i then 1 else 0) (fun i j _ => tangent_pos _ _)
  rw [edge_total] at hh
  exact hh.trans_eq (by norm_num [posPart,max_def])

theorem caps.negative (h : caps d) (hd : ∑ i, d i = 0) (n : ℕ)
    (hl : 2 ≤ n) (hu : n ≤ 4) : negPower d n ≤ 0.1^n + 12*1.5^n + 5*3.3^n := by
  have hh := h.majorize hd (K := 34.4) (fun i => (h.single i).le)
    (fun x => negPart x ^ n) (fun i => -(n:ℝ)*negPart (d i)^(n-1))
    (fun i j _ => tangent_neg n hl hu _ _)
  rw [edge_total _ (fun x => negPart x ^ n)] at hh
  have hz : n ≠ 0 := by omega
  exact hh.trans_eq (by norm_num [negPart,max_def,zero_pow hz])

theorem caps.negative_bounds (h : caps d) (hd : ∑ i, d i = 0) :
    negPower d 2 ≤ 82 ∧ negPower d 3 ≤ 221 ∧ negPower d 4 ≤ 654 := by
  exact ⟨(h.negative hd 2 le_rfl (by decide)).trans (by norm_num),
    (h.negative hd 3 (by decide) (by decide)).trans (by norm_num),
    (h.negative hd 4 (by decide) le_rfl).trans (by norm_num)⟩

theorem caps.variance (h : caps d) (hd : ∑ i, d i = 0) (hu : ∀ i, d i ≤ K) :
    varD d ≤ ceilingV K := by
  have hh := h.majorize hd hu (· ^ 2) (fun i => 2 * d i) (by
    intro i j _; linarith [sq_nonneg (edge K j - d i)])
  rw [edge_total K (· ^ 2)] at hh
  unfold varD specPow ceilingV pairSq
  linarith only [hh]

end
end Leech24.Rigidity
