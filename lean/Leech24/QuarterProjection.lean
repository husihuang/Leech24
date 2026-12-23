import Leech24.QuarterLine

/-!
# A fixed projection survives every displacement perpendicular to the shortest axis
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

theorem QuarterLine.projection (hy : QuarterLine w y) (h : EightBasis w b)
    (S : Strain T) (hd : Lowest (changeQ T b) i σ) :
    1/4-3*S.μ+2.5*σ ≤ |⟪T y,T (b i)⟫| := by
  let a (j) := b.repr y j * ⟪T (b j),T (b i)⟫
  have he : ⟪T y,T (b i)⟫ = ∑ j, a j := by
    rw [← b.sum_repr y,map_sum,sum_inner]
    exact sum_congr rfl fun j _ => by rw [map_smul,real_inner_smul_left]
  have ha (j) : |b.repr y j| = 1/4 := by rw [b.repr_apply_apply,real_inner_comm,hy.flat h]
  have hj : |a i| = 1/4*(1-σ) := by
    have hp := hd.first
    unfold changeQ at hp
    unfold a
    rw [abs_mul,ha,real_inner_self_eq_norm_sq,← q,
      abs_of_nonneg (q_nonneg _)]
    linarith
  have hh (j : Ax) (hne : j ≠ i) : |a j| ≤ (changeQ T b j-σ)/8 := by
    unfold a
    rw [abs_mul,ha]
    have hz := h.cross S.pack hne
    rw [hd.first] at hz
    linarith only [hz]
  let s := (univ : Finset Ax).erase i
  have ht := (abs_sum_le_sum_abs a s).trans
    (sum_le_sum (s := s) fun j hj => hh j (mem_erase.mp hj).1)
  have hu : (∑ j ∈ s, changeQ T b j) + changeQ T b i = 24*S.μ :=
    (sum_erase_add _ _ (mem_univ i)).trans (S.change_sum b)
  have hc : s.card = 23 := by simp [s,Ax]
  rw [hd.first] at hu
  rw [← sum_div,sum_sub_distrib,sum_const,hc,nsmul_eq_mul] at ht
  push_cast at ht
  have hf : ⟪T y,T (b i)⟫ - (∑ j ∈ s, a j) = a i := by
    rw [he,← sum_erase_add univ a (mem_univ i)]
    unfold s; ring
  have hl := abs_sub (⟪T y,T (b i)⟫) (∑ j ∈ s, a j)
  rw [hf,hj] at hl
  linarith only [ht,hu,hl]

theorem QuarterLine.image (hy : QuarterLine w y) (h : EightBasis w b)
    (S : Strain T) (hd : Lowest (changeQ T b) i σ) :
    1.5 + 6*σ - 6*S.μ ≤ q (T y) := by
  obtain ⟨ha,hb⟩ := hy.pair h S i
  rw [q_sub] at ha
  rw [q_add] at hb
  have ht := hd.first
  unfold changeQ at ht
  have hh := hy.projection h S hd
  rcases le_total 0 ⟪T y,T (b i)⟫ with h1|h1
  · rw [abs_of_nonneg h1] at hh; linarith
  rw [abs_of_nonpos h1] at hh; linarith

end
end Leech24.Rigidity
