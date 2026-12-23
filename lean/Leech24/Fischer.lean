import Leech24.EighthMetric
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# A positive pairing on homogeneous polynomials by repeated differentiation
-/
namespace Leech24.Zonal
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame MvPolynomial

abbrev Poly := MvPolynomial Ax ℝ
abbrev D (i : Ax) := pderiv (R := ℝ) i

theorem D_comm (i j : Ax) (p : Poly) : D i (D j p) = D j (D i p) := by
  unfold D
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p k h =>
    simp only [pderiv_mul,pderiv_X,Pi.single_apply,map_add,h]
    split_ifs <;> simp
    ring

theorem D_const (i : Ax) (n : ℕ) : D i (n:Poly) = 0 := by
  rw [← map_natCast (C : ℝ →+* Poly),D,pderiv_C]

def fischer : ℕ → Poly → Poly → ℝ
  | 0,p,r => eval 0 p * eval 0 r
  | n+1,p,r => ∑ i, fischer n (D i p) (D i r)

theorem fischer_zero (n : ℕ) (p : Poly) : fischer n p 0 = 0 := by
  induction n generalizing p with
  | zero => simp [fischer]
  | succ n ih => simp [fischer,ih]

theorem fischer_pos (n : ℕ) (p : Poly) : 0 ≤ fischer n p p := by
  induction n generalizing p with
  | zero => exact mul_self_nonneg _
  | succ n ih =>
    rw [fischer]
    exact Finset.sum_nonneg fun _ _ => ih _

theorem symmetry (n : ℕ) (p r : Poly) : fischer n p r = fischer n r p := by
  induction n generalizing p r with
  | zero => exact mul_comm _ _
  | succ n ih =>
    rw [fischer,fischer]
    exact Finset.sum_congr rfl fun _ _ => ih _ _

theorem fischer_add (n : ℕ) (p r s : Poly) :
    fischer n p (r+s) = fischer n p r + fischer n p s := by
  induction n generalizing p r s with
  | zero => simp [fischer,mul_add]
  | succ n ih => simp only [fischer,map_add,ih,Finset.sum_add_distrib]

theorem fischer_sub (n : ℕ) (p r s : Poly) :
    fischer n p (r-s) = fischer n p r - fischer n p s := by
  rw [eq_sub_iff_add_eq,← fischer_add,sub_add_cancel]

theorem fischer_sum {ι : Type*} (n : ℕ) (p : Poly) (s : Finset ι) (g : ι → Poly) :
    fischer n p (∑ i ∈ s, g i) = ∑ i ∈ s, fischer n p (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,fischer_add,ih,Finset.sum_insert hi]

theorem fischer_C (n : ℕ) (p r : Poly) (t : ℝ) :
    fischer n p (C t*r) = t * fischer n p r := by
  induction n generalizing p r with
  | zero => simp [fischer]; ring
  | succ n ih => simp only [fischer,D,pderiv_C_mul,ih,Finset.mul_sum]

theorem fischer_nat (n : ℕ) (p r : Poly) (t : ℕ) :
    fischer n p ((t:Poly)*r) = (t:ℝ) * fischer n p r := by
  rw [← map_natCast (C : ℝ →+* Poly),fischer_C]

theorem fischer_adj (n : ℕ) (p r : Poly) (i : Ax) :
    fischer (n+1) p (X i*r) = (n+1:ℝ) * fischer n (D i p) r := by
  have aux (k : ℕ) (p r : Poly) :
      fischer (k+1) p (X i*r) = fischer k (D i p) r +
      ∑ j, fischer k (D j p) (X i*D j r) := by
    have he (j : Ax) : fischer k (D j p) (D j (X i*r)) =
        (if j=i then fischer k (D j p) r else 0) + fischer k (D j p) (X i*D j r) := by
      rw [D,pderiv_mul,pderiv_X,Pi.single_apply,fischer_add]
      by_cases h : i=j
      · subst i; simp
      · simp [h,Ne.symm h,fischer_zero]
    rw [fischer]
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  induction n generalizing p r with
  | zero =>
    rw [aux]
    simp [fischer]
  | succ n ih =>
    rw [aux]
    have ht (j : Ax) : fischer (n+1) (D j p) (X i*D j r) =
        (n+1:ℝ) * fischer n (D j (D i p)) (D j r) := by rw [ih,D_comm]
    simp only [ht,← Finset.mul_sum,Nat.cast_succ]
    rw [fischer]
    ring

end
end Leech24.Zonal
