import Leech24.RelaxedAxis

/-!
# Every representative of squared length twelve has flat frame coordinates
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
open Cycles
variable {S : Strain T} {c : ℝ}

def QuarterLine (w y : Space) := (sqrt 8 • y) ∈ paritySet Standard.Λ w ∧ q y = 3/2

theorem EightBasis.axis_length (b : OrthonormalBasis Ax ℝ Space) (i : Ax) :
    q (sqrt 8 • b i) = 8 := by
  rw [q_smul,Real.sq_sqrt (by norm_num),q,b.norm_eq_one]
  norm_num

theorem QuarterLine.twelve (hy : QuarterLine w y) : q (sqrt 8 • y) = 12 := by
  rw [q_smul,Real.sq_sqrt (by norm_num),hy.2]
  norm_num

theorem QuarterLine.distinct (hy : QuarterLine w y)
    (b : OrthonormalBasis Ax ℝ Space) (i : Ax) :
    sqrt 8 • y ≠ sqrt 8 • b i ∧ sqrt 8 • y ≠ -(sqrt 8 • b i) := by
  have hv := hy.twelve
  constructor <;> intro hh <;>
    simp only [hh,q_neg,EightBasis.axis_length] at hv <;> norm_num at hv

theorem QuarterLine.bound (hy : QuarterLine w y) (h : EightBasis w b) (i : Ax) :
    |⟪y,b i⟫| ≤ 1/4 := by
  obtain ⟨hx,hn⟩ := hy.distinct b i
  obtain ⟨ha,hb⟩ := parity_two_sided standard_min (h.source i).1
    (hy.1.2.symm.trans (h.source i).2) hx hn
  rw [q_sub,hy.twelve,EightBasis.axis_length,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc (sqrt 8),← sq (sqrt 8),Real.sq_sqrt (by norm_num)] at ha
  rw [q_add,hy.twelve,EightBasis.axis_length,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc (sqrt 8),← sq (sqrt 8),Real.sq_sqrt (by norm_num)] at hb
  rw [abs_le]
  constructor <;> linarith

theorem QuarterLine.flat (hy : QuarterLine w y) (h : EightBasis w b) (i : Ax) :
    |⟪y,b i⟫| = 1/4 := by
  have he := (quad_one b y).trans hy.2
  simp only [quad,one_mul] at he
  have hq (j : Ax) : 0 ≤ (1/4:ℝ)^2 - ⟪y,b j⟫^2 := by
    apply sub_nonneg.mpr
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy.bound h j) 2
  have hs := single_le_sum (f := fun j => (1/4:ℝ)^2 - ⟪y,b j⟫^2) (fun j _ => hq j) (mem_univ i)
  rw [sum_sub_distrib,he,sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card Ax = 24 from Fintype.card_fin _] at hs
  push_cast at hs
  refine le_antisymm (hy.bound h i) (le_of_sq_le_sq ?_ (abs_nonneg _))
  rw [sq_abs]
  linarith only [hs]

theorem QuarterLine.pair (hy : QuarterLine w y) (h : EightBasis w b)
    (S : Strain T) (i : Ax) :
    2 ≤ q (T y - T (b i)) ∧ 2 ≤ q (T y + T (b i)) := by
  obtain ⟨hx,hn⟩ := hy.distinct b i
  have ha := hy.1.2.symm.trans (h.source i).2
  have h₁ := S.pack.pair ha hx
  have h₂ := S.pack.pair (ha.neg (h.source i).1) hn
  rw [map_smul,map_smul,← smul_sub,q_smul,Real.sq_sqrt (by norm_num)] at h₁
  rw [map_neg,sub_neg_eq_add,map_smul,map_smul,← smul_add,q_smul,Real.sq_sqrt (by norm_num)] at h₂
  constructor <;> linarith

end
end Leech24.Rigidity
