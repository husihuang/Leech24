import Leech24.SignedDisplacement

/-!
# Green weights before and after subtraction of the minimum
-/
namespace Leech24.SignedWeights
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

open Intrusion Frame.Shell
variable {S : Strain P} {j : Fin r → Fin n} {a : Fin r} {i : Fin n}

def row (j : Fin r → Fin n) (a : Fin r) (i : Fin n) : ℝ :=
  -(7/4)*(n:ℝ)*green (j a) i

def correction (n : ℕ) : ℝ := 7*((n:ℝ)^2-1)/48

def adjusted (j : Fin r → Fin n) (a : Fin r) (i : Fin n) : ℝ :=
  row j a i + correction n

def Matches (H : Hole Standard.Λ (Fin r) (Fin n)) (x : Space) (j : Fin r → Fin n) :=
  ∀ a i, ⟪x,H.y a i⟫ = 1/(n:ℝ) - if i = j a then 1 else 0

theorem vanishes (hf : Family r n) (j : Fin r → Fin n) (a : Fin r) :
    ∑ i, row j a i = 0 := by
  rw [show (∑ i, row j a i) = (-(7/4)*n)*∑ i, green (j a) i from (mul_sum _ _ _).symm,
    hf.row,mul_zero]

theorem no_cost (hf : Family r n) (j : Fin r → Fin n) : Hole.cost (row j) = 0 := by
  simp only [Hole.cost,vanishes hf,zero_div,sum_const_zero]

omit [NeZero r] in
theorem formula (j : Fin r → Fin n) (a : Fin r) (i : Fin n) :
    adjusted j a i = 7/8 * ((j a-i).val:ℝ)*((n:ℝ)-(j a-i).val) := by
  have hn := (len_pos n).ne'
  rw [adjusted,row,green,ExteriorBounds.numerator,correction]
  push_cast
  field_simp
  ring

omit [NeZero r] in
theorem normalized (j : Fin r → Fin n) : Normalized (adjusted j) := by
  constructor
  · intro a i
    rw [formula]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (j a-i).isLt.le))
  exact fun a => ⟨j a,by simp [formula]⟩

theorem actual_cost (hf : Family r n) (j : Fin r → Fin n) :
    Hole.cost (adjusted j) = (r:ℝ)*correction n := by
  have hp := (len_pos n).ne'
  simp only [Hole.cost,adjusted,sum_add_distrib,vanishes hf,sum_const,card_univ,
    Fintype.card_fin,zero_add,nsmul_eq_mul]
  field_simp

omit [NeZero n] [NeZero r] in
theorem same_response (j : Fin r → Fin n) (y : Space) :
    H.response (adjusted j) y = H.response (row j) y := by
  simpa only [sub_neg_eq_add,adjusted] using H.response_sub (row j) (fun _ => -correction n) y

theorem lap_eq (hf : Family r n) (j : Fin r → Fin n) (a : Fin r) (i : Fin n) :
    lap (row j a) i = 7/4*(1 - n*(if i=j a then 1 else 0:ℝ)) := by
  have he : lap (row j a) i = -(7/4)*n*lap (green (j a)) i := by
    simp only [lap,row]; ring
  rw [he,hf.laplacian]
  have hp := (len_pos n).ne'
  field_simp
  ring

theorem response (hf : Family r n) (hg : IsGram H.y) (hm : Matches H x j)
    (y : Space) : H.response (row j) y = 7/4*n*⟪y,x⟫ := by
  let v := ∑ a, ∑ i, row j a i • H.y a i
  have he (u : Space) : H.response (row j) u = ⟪u,v⟫ := by
    simp only [Hole.response,v,inner_sum,real_inner_smul_right]
  have hv : v = (7/4*(n:ℝ)) • x := by
    apply sub_eq_zero.mp
    apply H.total
    intro a i
    rw [inner_sub_left,real_inner_smul_left,hm a i,real_inner_comm _ v,← he,
      response_lap hg,lap_eq hf]
    have hp := (len_pos n).ne'
    field_simp
    ring
  rw [he,hv,real_inner_smul_right]

end
end Leech24.SignedWeights
