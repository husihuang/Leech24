import Leech24.EquationD5

/-!
# Two marked positions on a cycle, with multiplicity
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}

def pairMark (i j v : Fin n) : ℕ :=
  (if v=i then 1 else 0) + (if v=j then 1 else 0)

omit [NeZero n] in
theorem pair_form {f : Fin n → ℕ} (hf : ∑ i, f i = 2) :
    ∃ i j, f = pairMark i j := by
  have hn : ∃ i, f i ≠ 0 := by
    by_contra! h; simp [h] at hf
  obtain ⟨i,hi⟩ := hn
  let g := fun v => f v - if v=i then 1 else 0
  have he (v) : f v = g v + if v=i then 1 else 0 := by
    by_cases h : v=i
    · subst v; simp only [g,ite_true]; omega
    simp [g,h]
  have hg : ∑ v, g v = 1 := by
    conv at hf => lhs; arg 2; ext v; rw [he v]
    rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)] at hf
    omega
  obtain ⟨j,hj⟩ := unit_mass hg
  refine ⟨i,j,funext fun v => ?_⟩
  rw [he,hj,pairMark,add_comm]

def pairNum (i j : Fin n) :=
  ExteriorBounds.numerator (i-i) + ExteriorBounds.numerator (i-j) +
  ExteriorBounds.numerator (j-i) + ExteriorBounds.numerator (j-j)

omit [NeZero n] in
theorem pair_sum (f : Fin n → ℝ) (i j : Fin n) :
    ∑ v, (pairMark i j v:ℝ)*f v = f i + f j := by
  simp [pairMark,add_mul,ite_mul,sum_add_distrib]

theorem pair_energy (i j : Fin n) : 12*n*rowEnergy (pairMark i j) = (pairNum i j:ℝ) := by
  have he (v : Fin n) :
      ∑ z, (pairMark i j v:ℝ)*pairMark i j z*green v z =
        (pairMark i j v:ℝ)*(green v i + green v j) := by
    simp only [mul_assoc,← mul_sum,pair_sum (green v)]
  rw [rowEnergy]
  simp_rw [he]
  rw [pair_sum (fun v => green v i + green v j),pairNum]
  unfold green
  push_cast
  have hn := (len_pos n).ne'
  field_simp
  ring

def run4 (f : Fin n → ℕ) (i : Fin n) : Prop :=
  f i = 0 ∧ f (i+1) = 0 ∧ f (i+2) = 0 ∧ f (i+3) = 0

instance (f : Fin n → ℕ) (i : Fin n) : Decidable (run4 f i) := by
  unfold run4; infer_instance

set_option maxHeartbeats 2400000 in
theorem pair7 : ∀ i j : Fin 7, (∃ u, run4 (pairMark i j) u) ∨ pairNum i j ≤ 48 := by
  decide +kernel

set_option maxHeartbeats 2400000 in
theorem pair9 : ∀ i j : Fin 9, ∃ u, run4 (pairMark i j) u := by
  decide +kernel

end
end Leech24.Intrusion
