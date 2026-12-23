import Leech24.MixedAxes
import Leech24.GolayPolynomial

/-!
# Testing the minimal shell before normalization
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
variable {m j₀ : ℕ} {u : Space}

def mean4 (f : Space → ℝ) := (∑ z ∈ shell4, f z) / 196560

theorem mean_eq (f : Space → ℝ) : mean4 f = avg (fun x => f ((2:ℝ) • x)) := by
  simp [mean4,avg,unitPt,smul_smul]

theorem mean4_add (f g : Space → ℝ) :
    mean4 (fun z => f z + g z) = mean4 f + mean4 g := by
  simp only [mean4,Finset.sum_add_distrib,add_div]

theorem mean4_mul (c : ℝ) (f : Space → ℝ) :
    mean4 (fun z => c * f z) = c * mean4 f := by
  simp only [mean4,← Finset.mul_sum,mul_div_assoc]

theorem mean4_congr (h : ∀ z ∈ shell4, f z = g z) : mean4 f = mean4 g :=
  congrArg (· / (196560:ℝ)) (sum_congr rfl h)

theorem mean4_le (h : ∀ z ∈ shell4, f z ≤ g z) : mean4 f ≤ mean4 g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by norm_num)

theorem mean4_hit (h : 0 < mean4 f) : ∃ z ∈ shell4, 0 < f z := by
  by_contra! hh
  exact (div_nonpos_of_nonpos_of_nonneg (sum_nonpos hh)
    (by norm_num : (0:ℝ) ≤ 196560)).not_gt h

theorem mean4_zero_hit (hp : 0 < mean4 f) (hn : ∀ z ∈ shell4, 0 ≤ f z)
    (hz : mean4 (fun z => f z * g z) = 0) :
    ∃ z ∈ shell4, 0 < f z ∧ 0 ≤ g z := by
  obtain ⟨z,hz',ht⟩ := mean4_hit hp
  by_contra! hh
  have he : (∑ a ∈ shell4, f a * g a) < 0 := by
    refine sum_neg' (fun x hx => ?_) ⟨z,hz',mul_neg_of_pos_of_neg ht (hh z hz' ht)⟩
    rcases (hn x hx).eq_or_lt with he|he
    · rw [← he,zero_mul]
    exact (mul_neg_of_pos_of_neg he (hh x hx he)).le
  exact (div_neg_of_neg_of_pos he (by norm_num : (0:ℝ) < 196560)).ne hz

def M (w v : Space) (n m : ℕ) := mean4 (fun z => ⟪z,w⟫^n * ⟪z,v⟫^m)

theorem M_eq (w v : Space) (n m : ℕ) :
    M w v n m = mix ((2:ℝ) • w) ((2:ℝ) • v) n m := by
  rw [M,mean_eq,mix]
  simp only [real_inner_smul_left,real_inner_smul_right]

theorem M_even (ho : ⟪v,w⟫ = 0) (hw : q w = A) (n m : ℕ) (hu : n+m ≤ 5) :
    M w v (2*n) (2*m) = mixedConst n m * (4*A)^n * (4*q v)^m := by
  rw [M_eq,mix_even (by simp [real_inner_smul_left,real_inner_smul_right,ho]) hu,q_smul,q_smul,hw]
  ring

theorem M_odd (ho : ⟪v,w⟫ = 0) (n m : ℕ) (hu : n+m ≤ 4) :
    M w v (2*n+1) (2*m+1) = 0 := by
  rw [M_eq,mix_odd (by simp [real_inner_smul_left,real_inner_smul_right,ho]) hu]

theorem shell_interval {r : ℤ} (hz : x ∈ shell4) (hw : w ∈ Standard.Λ)
    (hq : q w = 2*(r:ℝ)) (hne : w ≠ x) (ho : w ≠ -x) :
    ∃ k : ℤ, ⟪x,w⟫ = k ∧ -r ≤ k ∧ k ≤ r := by
  obtain ⟨k,hk⟩ := standard_even.self_dual_subset (mem_sphere.mp hz).1 _ hw
  obtain ⟨hl,hu⟩ := dot_bounds hz hw hne ho
  exact ⟨_,hk,by exact_mod_cast (show -(r:ℝ) ≤ (k:ℝ) by linarith),
    by exact_mod_cast (show (k:ℝ) ≤ r by linarith)⟩

end
end Leech24.Rigidity
