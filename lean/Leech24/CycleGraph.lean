import Leech24.GolayPolynomial
import Leech24.Hole

/-!
# The Laplacian of a finite cycle
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

def lap (f : Fin n → ℝ) (i : Fin n) := 2*f i - f (i-1) - f (i+1)

def edge (i j : Fin n) : ℤ :=
  (if j=i then 2 else 0) - (if j=i-1 then 1 else 0) - (if j=i+1 then 1 else 0)

def gram (a : Fin r) (i : Fin n) (b : Fin r) (j : Fin n) : ℤ :=
  if b=a then edge i j else 0

theorem edge_apply (f : Fin n → ℝ) (i : Fin n) : ∑ j, (edge i j:ℝ)*f j = lap f i := by
  simp [edge,sub_mul,ite_mul,sum_sub_distrib,lap]

theorem gram_apply (d : Fin r → Fin n → ℝ) (a : Fin r) (i : Fin n) :
    ∑ b, ∑ j, (gram a i b j : ℝ)*d b j = lap (d a) i := by
  rw [sum_eq_single a]
  · simpa only [gram,if_pos rfl] using edge_apply (d a) i
  · intro b _ h; simp [gram,h]
  · simp

theorem edge_sum (i : Fin n) : ∑ j, (edge i j:ℝ) = 0 := by
  have he := edge_apply (fun _ => (1:ℝ)) i
  norm_num [lap] at he
  exact he

theorem period_const (he : ∀ j, f (j+1) = f j) (i : Fin n) : f i = f 0 := by
  have hs (k : ℕ) : f (Fin.ofNat n k) = f 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hh : Fin.ofNat n (k+1) = Fin.ofNat n k + 1 := by
        apply Fin.ext
        simp only [Fin.ofNat,Fin.val_add]
        simp [Nat.add_mod]
      rw [hh,he,ih]
  simpa [Fin.ofNat,Nat.mod_eq_of_lt i.isLt] using hs i.val

theorem lap_const (hf : ∀ i, lap f i = 0) (i : Fin n) : f i = f 0 := by
  let d := fun j => f j - f (j-1)
  have hd (j : Fin n) : d (j+1) = d j := by
    have hh := hf j
    rw [lap] at hh
    unfold d; rw [add_sub_cancel_right]; linarith
  have hz : ∑ j, d j = 0 := by
    unfold d
    rw [sum_sub_distrib,show (∑ j, f (j-1)) = ∑ j, f j from
      Equiv.sum_comp (Equiv.subRight 1) f,sub_self]
  simp_rw [period_const hd] at hz
  rw [sum_const,nsmul_eq_mul,mul_eq_zero] at hz
  have he : d 0 = 0 := hz.resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  apply period_const _ i
  intro j
  have hh := (period_const hd (j+1)).trans he
  unfold d at hh
  rwa [add_sub_cancel_right,sub_eq_zero] at hh

end
end Leech24.Cycles
