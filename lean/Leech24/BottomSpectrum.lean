import Leech24.FlexTable

/-!
# The lower endpoint of the spectrum, including the case of no contraction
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

variable {h : ℝ}

structure Bottom (d : Ax → ℝ) (h : ℝ) : Prop where
  nonneg : 0 ≤ h
  bound : h ≤ 2.3
  lower : ∀ i, -(1+h) ≤ d i
  attained : 0 < h → ∃ i, d i = -(1+h)

theorem Strain.bottom (S : Strain T) : ∃ h, Bottom S.δ h := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image S.δ univ_nonempty
  refine ⟨max 0 (-1-S.δ i),le_max_left _ _,max_le (by norm_num)
    (by linarith [S.above i]),fun j => ?_,fun hp => ?_⟩
  · linarith only [hi j (mem_univ _),le_max_right (0:ℝ) (-1-S.δ i)]
  refine ⟨i,?_⟩
  rcases le_total (-1-S.δ i) 0 with he|he
  · rw [max_eq_left he] at hp; exact (lt_irrefl _ hp).elim
  rw [max_eq_right he]; ring

theorem Bottom.form (hb : Bottom S.δ h) (x : Space) :
    (1-h*S.μ)*q x ≤ q (T x) := by
  have hh : -(1+h)*q x ≤ quad S.basis S.δ x := by
    rw [← quad_one S.basis x]
    unfold quad
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (hb.lower i) (sq_nonneg _)
  rw [S.evaluated]
  linarith only [mul_le_mul_of_nonneg_left hh S.pos.le]
theorem Bottom.rayleigh (hb : Bottom S.δ h) (x : Space) (i : Ax) :
    (S.δ i+(1+h)) * ⟪x,S.basis i⟫^2 ≤ quad S.basis S.δ x + (1+h)*q x := by
  rw [← quad_one S.basis x]
  unfold quad
  rw [Finset.mul_sum,← sum_add_distrib]
  have hh (k : Ax) : S.δ k * ⟪x,S.basis k⟫^2 + (1+h)*(1 * ⟪x,S.basis k⟫^2) =
      (S.δ k + (1+h)) * ⟪x,S.basis k⟫^2 := by ring
  simp_rw [hh]
  exact single_le_sum (f := fun k => (S.δ k + (1+h)) * ⟪x,S.basis k⟫^2)
    (fun k _ => mul_nonneg (by linarith [hb.lower k]) (sq_nonneg _)) (mem_univ i)

theorem Bottom.axis (hm : Bottom S.δ h) (i : Ax) :
    ∃ w b, EightBasis w b ∧ ∃ j, S.μ*(S.δ i - (h-1)) ≤ 2*changeQ T b j := by
  obtain ⟨w,b,hb,j,hj⟩ := axis_approx (v := S.basis i) (by simp [q,S.basis.norm_eq_one])
  have he := hm.rayleigh (b j) i
  have hh := (mul_le_mul_of_nonneg_left hj (by linarith [hm.lower i] : 0 ≤ S.δ i+(1+h))).trans he
  have hq : q (b j) = 1 := by simp [q,b.norm_eq_one]
  rw [hq] at hh
  refine ⟨w,b,hb,j,?_⟩
  rw [changeQ,S.evaluated,hq]
  linarith only [mul_le_mul_of_nonneg_left hh S.pos.le]

end
end Leech24.Rigidity
