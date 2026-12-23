import Leech24.InsertionRule

/-!
# A recursion for the moments of a coordinate projection
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}

def Z (b : OrthonormalBasis Ax ℝ Space) (s : Finset Ax) (x : Space) :=
  ∑ j ∈ s, ⟪x,b j⟫^2

def flag (s : Finset Ax) (i : Ax) : ℝ := if i ∈ s then 1 else 0

theorem projection_rule (b : OrthonormalBasis Ax ℝ Space) (s : Finset Ax) (i : Ax) :
    Rule (b i) 2 (Z b s) (fun x => 2 * flag s i * ⟪x,b i⟫) := by
  have hh := Rule.sum s (n := 2) (w := b i)
    (f := fun j x => ⟪x,b j⟫^2) (g := fun j x => ((2:ℕ):ℝ) * ⟪x,b j⟫^(2-1:ℕ) * ⟪b i,b j⟫)
    (fun j _ => (linear_rule (b i) (b j)).pow 2)
  refine hh.congr (fun _ => rfl) (fun x => ?_)
  simp [orthonormal_iff_ite.mp b.orthonormal,flag]

def momentZ (b : OrthonormalBasis Ax ℝ Space) (s : Finset Ax) (k : ℕ) :=
  avg (fun x => Z b s x ^ k)

def oneAxis (b : OrthonormalBasis Ax ℝ Space) (s : Finset Ax) (k : ℕ) (i : Ax) :=
  avg (fun x => ⟪x,b i⟫^2 * Z b s x ^ k)

theorem axis_step (b : OrthonormalBasis Ax ℝ Space) (s : Finset Ax) (i : Ax) (hk : k ≤ 4) :
    (2*(k:ℝ)+24) * oneAxis b s k i =
      momentZ b s k + 2*k*flag s i * oneAxis b s (k-1) i := by
  have hh := (((projection_rule b s i).pow k).mul (linear_rule (b i) (b i))).evaluate hk
  have hl (x) : ⟪x,b i⟫ * (Z b s x ^ k * ⟪x,b i⟫) = ⟪x,b i⟫^2 * Z b s x^k := by ring
  have hr (x) : (k:ℝ) * Z b s x ^ (k-1) * (2 * flag s i * ⟪x,b i⟫) * ⟪x,b i⟫ +
      Z b s x ^ k * ⟪b i,b i⟫ =
      Z b s x ^ k + 2*k*flag s i * (⟪x,b i⟫^2 * Z b s x^(k-1)) := by
    rw [orthonormal_iff_ite.mp b.orthonormal,if_pos rfl]; ring
  simp_rw [hl,hr] at hh
  rw [avg_add,avg_mul (2*k*flag s i)] at hh
  exact hh

theorem axis_sum (b : OrthonormalBasis Ax ℝ Space) (s : Finset Ax) (k : ℕ) :
    ∑ i ∈ s, oneAxis b s k i = momentZ b s (k+1) := by
  unfold oneAxis momentZ
  rw [← avg_sum s (fun i x => ⟪x,b i⟫^2 * Z b s x^k)]
  refine avg_congr fun x => ?_
  rw [← Finset.sum_mul,pow_succ',Z]

end
end Leech24.Rigidity
