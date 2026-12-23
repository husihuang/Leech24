import Leech24.AxisProjection
import Leech24.GramSums

/-!
# The weighted projection moments in Appendix C.5
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}

def quad (b : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (x : Space) :=
  ∑ i, d i * ⟪x,b i⟫ ^ 2

theorem at_diag {F : Space →ₗ[ℝ] Space} (h : Diagonalizes F b d) (x : Space) :
    q (F x) = quad b d x := by
  rw [h.form,quad]
  refine Finset.sum_congr rfl fun i _ => ?_
  change d i * (b.repr x i)^2 = _
  rw [b.repr_apply_apply,real_inner_comm]

theorem quad_one (b : OrthonormalBasis Ax ℝ Space) (x : Space) :
    quad b (fun _ => 1) x = q x := by
  have h : Diagonalizes LinearMap.id b (fun _ => 1) := fun i => by
    simp [gram]
  exact (at_diag h x).symm

def stretch (b : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (s : Finset Ax) (k : ℕ) :=
  avg (fun x => quad b d x * Z b s x ^ k)

theorem stretch_sum (b : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (s : Finset Ax) (k : ℕ) :
    stretch b d s k = ∑ i, d i * oneAxis b s k i := by
  simp only [stretch,quad,Finset.sum_mul,mul_assoc]
  rw [avg_sum Finset.univ (fun i x => d i * (⟪x,b i⟫^2 * Z b s x^k))]
  exact Finset.sum_congr rfl fun _ _ => avg_mul _ _

theorem stretch_eq (b : OrthonormalBasis Ax ℝ Space) (hd : ∑ i, d i = 0)
    (s : Finset Ax) (hk : k ≤ 4) :
    (s.card:ℝ)*(2*(k:ℝ)+24) * stretch b d s k =
      (2*(k:ℝ)) * (∑ i ∈ s, d i) * momentZ b s k := by
  rw [stretch_sum,Finset.mul_sum]
  have he (i : Ax) : (s.card:ℝ)*(2*(k:ℝ)+24) * (d i * oneAxis b s k i) =
      (s.card:ℝ)*momentZ b s k*d i + (2*k*momentZ b s k) * (d i*flag s i) := by
    rw [mul_left_comm,axis_moment _ _ _ hk]; ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hd,mul_zero,zero_add]
  have hh : ∑ i, d i*flag s i = ∑ i ∈ s, d i := by
    have he : s = Finset.univ.filter fun i => i ∈ s := by ext; simp
    conv => rhs; rw [he,Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by simp only [flag]; split <;> simp
  rw [hh]; ring

def coeff (l : ℝ) (k : ℕ) := 2*(k:ℝ)*betaM l k / (l*(2*k+24))

def weighted (b : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (s : Finset Ax) (k : ℕ) :=
  avg (fun x => (1 + quad b d x) * Z b s x ^ k)

theorem weighted_eq (b : OrthonormalBasis Ax ℝ Space) (hd : ∑ i, d i = 0)
    (hs : s.Nonempty) (hk : k ≤ 4) :
    weighted b d s k = betaM s.card k + coeff s.card k * (∑ i ∈ s, d i) := by
  have he := stretch_eq b hd s hk
  have hv := moment_eval b hs (show k ≤ 5 by omega)
  rw [hv] at he
  have hp : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  simp only [weighted,add_mul,one_mul]
  rw [avg_add]
  change momentZ b s k + stretch b d s k = _
  rw [hv,add_right_inj,coeff]
  field_simp
  linear_combination he

end
end Leech24.Rigidity
