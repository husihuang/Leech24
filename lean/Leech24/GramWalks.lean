import Leech24.WeightedSite

/-!
# Trace powers of a weighted Gram operator by summing closed walks
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {y₀ : I → Space} {a : I → ℝ} {E : I → I → ℝ} {p h : I}

variable {R : Type} [CommSemiring R]

def path (a : I → R) (E : I → I → R) : ℕ → I → I → R
  | 0, i, j => E i j
  | n+1, i, j => ∑ k, a k * E i k * path a E n k j

def closed (a : I → R) (E : I → I → R) (n : ℕ) :=
  ∑ i, a i * path a E n i i

def GramOf (y : I → Space) (E : I → I → ℝ) := ∀ i j, ⟪y i,y j⟫ = E i j

theorem Resolves.walk (hr : Resolves y₀ a u r) (he : GramOf y₀ E)
    (n : ℕ) (i j : I) :
    path a E n i j =
      ∑ t, (r t)^n * ⟪y₀ i,u t⟫ * ⟪y₀ j,u t⟫ := by
  induction n generalizing i j with
  | zero =>
    rw [path,← he i j,← u.sum_inner_mul_inner (y₀ i) (y₀ j)]
    exact sum_congr rfl (fun t _ => by rw [pow_zero,one_mul,real_inner_comm (y₀ j)])
  | succ k ih =>
    simp only [path,ih,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    calc
      _ = (r t)^k * (∑ l, a l * ⟪y₀ i,y₀ l⟫ * ⟪y₀ l,u t⟫) * ⟪y₀ j,u t⟫ := by
        rw [mul_sum,sum_mul]
        exact sum_congr rfl (fun l _ => by rw [he i l]; ring)
      _ = _ := by rw [hr.fourier,pow_succ]; ring

theorem Resolves.trace (hr : Resolves y₀ a u r) (he : GramOf y₀ E) (n : ℕ) :
    closed a E n = specPow r (n+1) := by
  unfold closed specPow
  simp only [hr.walk he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  calc
    _ = (r t)^n * (∑ l, a l * ⟪y₀ l,u t⟫^2) := by
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    _ = _ := by rw [hr.scalar,pow_succ]

theorem Resolves.trace_two (hr : Resolves y₀ a u r) (ha : ∑ i, a i = 1)
    (hq : ∀ i, q (y₀ i) = 2) : ∑ i, r i = 2 := by
  have hh := hr.trace (E := fun i j => ⟪y₀ i,y₀ j⟫) (fun _ _ => rfl) 0
  unfold q at hq
  simp only [Nat.zero_add,specPow,pow_one,closed,path,real_inner_self_eq_norm_sq,hq,← sum_mul,
    ha,one_mul] at hh
  exact hh.symm

end
end Leech24.Symmetry
