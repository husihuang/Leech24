import Leech24.Synthesis

/-!
# Equation (16) by a greedy choice of signs
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem choose_signs (y : Ax → Space) (S : Finset Ax) :
    ∃ ε : Ax → ℝ, (∀ i, |ε i| = 1) ∧ q (∑ i ∈ S, ε i • y i) ≤ ∑ i ∈ S, q (y i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨ε,hε,hq⟩ := ih
    let a := ∑ j ∈ S, ε j • y j
    obtain ⟨r,hr,hh⟩ : ∃ r : ℝ, |r| = 1 ∧ q (r • y i + a) ≤ q (y i)+q a := by
      rcases le_total ⟪y i,a⟫ 0 with he|he
      · exact ⟨1,abs_one,by rw [one_smul,q_add]; linarith⟩
      exact ⟨-1,by norm_num,by rw [neg_one_smul,q_add,q_neg,inner_neg_left]; linarith⟩
    let σ (j : Ax) := if j = i then r else ε j
    have ha : ∑ j ∈ S, σ j • y j = a := by
      exact Finset.sum_congr rfl fun j hj => by
        rw [show σ j = ε j from if_neg (by rintro rfl; contradiction)]
    refine ⟨σ,fun j => by unfold σ; split <;> first | exact hr | exact hε _,?_⟩
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ha,show σ i = r from if_pos rfl]
    exact hh.trans (add_le_add_left hq _)

def price (s t : ℝ) := (t+s)^2 / (1+t)

theorem Prepared.den (a : Prepared f t s) (i : Ax) : 0 < 1+t i := by
  by_cases hi : i = 0
  · rw [hi,a.first]; linarith [a.small]
  linarith [a.lower i hi,a.pos]

theorem Prepared.equation16 (a : Prepared f t s) :
    ∑ i, price s (t i) ≤ 4*s := by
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

end
end Leech24.Extraction
