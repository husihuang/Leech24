import Leech24.SelectSixTen

/-!
# Improving a nearby vector of squared length four, six or ten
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

def GoodEight (v : Space) :=
  ∃ u ∈ Standard.Λ, q u = 8 ∧ 2 ≤ ⟪v,u⟫ ∧ (⟪v,u⟫ ≤ 2 → (2:ℝ) • v ∈ Standard.Λ)

theorem trans_part (hv : q v = 1) (hw : q w = A) (hp : 0 < A) :
    ∃ u : Space, ⟪u,w⟫ = 0 ∧ q u = 1-⟪v,w⟫^2/A ∧
      ∀ z, ⟪z,u⟫ = ⟪v,z⟫ - ⟪v,w⟫/A * ⟪z,w⟫ := by
  refine ⟨v - (⟪v,w⟫/A) • w,?_,?_,?_⟩
  · rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,← q,hw]
    field_simp; ring
  · rw [q_sub,hv,q_smul,hw,real_inner_smul_right]
    field_simp; ring
  · intro z
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm v z]

theorem add_to_four (hv : q v = 1) (hw : w ∈ Standard.Λ) (hq : q w = 4)
    (hb : 3/2 ≤ ⟪v,w⟫) : GoodEight v := by
  obtain ⟨u,ho,hu,hd⟩ := trans_part hv hq (by norm_num)
  rcases lt_or_ge ⟪v,w⟫ 2 with ht|ht
  · have he : (2-⟪v,w⟫)^2 < 20/27*q u := by
      rw [hu]
      nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < 32*⟪v,w⟫-44 by linarith)]
    obtain ⟨z,hz,he',hz'⟩ := four_projection hw hq ho he
    rw [hd z,he',mul_zero,sub_zero] at hz'
    obtain ⟨hz,hz4⟩ := mem_sphere.mp hz
    refine ⟨z+w,Standard.Λ.add_mem hz hw,by rw [q_add,he',hq,hz4]; norm_num,?_⟩
    rw [inner_add_right]
    exact ⟨by linarith,fun hl => by exfalso; linarith⟩
  have he : (2:ℝ) • v = w := by
    apply sub_eq_zero.mp
    apply q_eq_zero.mp
    have hn := q_nonneg ((2:ℝ) • v - w)
    rw [q_sub,q_smul,hv,hq,real_inner_smul_left] at hn ⊢
    linarith
  obtain ⟨z,hz,hz0⟩ := right_angle hw hq
  obtain ⟨hz,hz4⟩ := mem_sphere.mp hz
  refine ⟨z+w,Standard.Λ.add_mem hz hw,by rw [q_add,hz0,hq,hz4]; norm_num,?_,fun _ => he.symm ▸ hw⟩
  rw [← he,real_inner_smul_right,real_inner_comm v z] at hz0
  rw [inner_add_right]; linarith

theorem subtract_six (hv : q v = 1) (hw : w ∈ Standard.Λ) (hq : q w = 6)
    (hb : 2 ≤ ⟪v,w⟫) : GoodEight v := by
  obtain ⟨u,ho,hu,hd⟩ := trans_part hv hq (by norm_num)
  have he : 0 < 2.001-5*⟪v,w⟫/6 → (2.001-5*⟪v,w⟫/6)^2 < 23/50*q u := by
    intro ht
    rw [hu]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht.le]
  obtain ⟨z,hz,hz1,hz'⟩ := six_projection hw hq ho he
  rw [hd z,hz1] at hz'
  obtain ⟨hz,hz4⟩ := mem_sphere.mp hz
  refine ⟨w-z,Standard.Λ.sub_mem hw hz,?_,?_⟩
  · rw [q_sub,real_inner_comm z w,hz1,hq,hz4]; norm_num
  rw [inner_sub_right]
  exact ⟨by linarith,fun hl => by exfalso; linarith⟩

theorem subtract_ten (hv : q v = 1) (hw : w ∈ Standard.Λ) (hq : q w = 10)
    (hb : 3 ≤ ⟪v,w⟫) : GoodEight v := by
  obtain ⟨u,ho,_,hd⟩ := trans_part hv hq (by norm_num)
  obtain ⟨z,hz,hz3,hz'⟩ := ten_projection hw hq ho
  rw [hd z,hz3] at hz'
  obtain ⟨hz,hz4⟩ := mem_sphere.mp hz
  refine ⟨w-z,Standard.Λ.sub_mem hw hz,?_,?_⟩
  · rw [q_sub,real_inner_comm z w,hz3,hq,hz4]; norm_num
  rw [inner_sub_right]
  exact ⟨by linarith,fun hl => by exfalso; linarith⟩

end
end Leech24.Rigidity
