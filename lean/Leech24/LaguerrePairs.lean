import Leech24.LaguerreSequence

/-!
# The transformation of every order-eleven Laguerre function
-/
namespace Leech24.Laguerre
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Intermediate Polynomial
open Real (pi exp)
variable {P H Q K : ℝ[X]} {s t a b x : ℝ}

theorem recurrence (n : ℕ) :
    family (n+2) = 2 * D (family (n+1)) + ((n:ℝ[X])+1)*((n:ℝ[X])+12)*family n := by
  rw [D,raise (n+1)]
  simp only [family,Nat.cast_add,Nat.cast_one]
  ring

theorem D_const (c : ℝ) (P : ℝ[X]) : D (C c*P) = C c*D P := by
  simp only [D,derivative_mul,derivative_C]
  ring

theorem paired_family (n : ℕ) : Paired (family n) (C ((-1:ℝ)^n)*family n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [family] using paired_one
  | one =>
    have h := paired_one.euler.mul 2
    convert h using 1 <;> norm_num [family,D,map_ofNat] <;> ring
  | more n h k =>
    have hh := (k.euler.mul 2).add (h.mul (((n:ℝ)+1)*((n:ℝ)+12)))
    rw [recurrence]
    convert hh using 1
    · simp [map_ofNat]
    · rw [D_const]
      simp only [map_mul,map_add,map_natCast,map_ofNat,map_pow,map_neg,map_one,pow_succ]
      ring

theorem paired_zero : Paired 0 0 := by simpa using paired_one.mul 0

theorem paired_sum {ι : Type*} (t : Finset ι) (A B : ι → ℝ[X])
    (h : ∀ i ∈ t, Paired (A i) (B i)) : Paired (∑ i ∈ t, A i) (∑ i ∈ t, B i) := by
  induction t using Finset.induction_on with
  | empty => simpa using paired_zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end
end Leech24.Laguerre
