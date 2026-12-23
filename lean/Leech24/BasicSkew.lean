import Leech24.QuadMoments
import Leech24.TrialForm

/-!
# Variance and the elementary lower bound on skewness in Appendix C.6
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Extraction Symmetry Finset
variable {b : OrthonormalBasis Ax ℝ Space} {i : Ax} {d : Ax → ℝ}
variable {n k j : ℕ} {u h A K V G : ℝ}

def thirdD (d : Ax → ℝ) := specPow d 3 / 2184
def fourthD (d : Ax → ℝ) := specPow d 4 / 312

theorem skew_basic (ha : admitted b d) (hd : ∑ i, d i = 0) :
    varD d ^ 2 - varD d ≤ thirdD d := by
  have hh : 0 ≤ avg (fun x => (1+quad b d x) * (quad b d x - varD d)^2) :=
    avg_nonneg fun z hz => mul_nonneg (ha z hz) (sq_nonneg _)
  have he (x : Space) : (1+quad b d x) * (quad b d x - varD d)^2 =
      quad b d x ^ 3 + (1-2*varD d) * quad b d x ^ 2 +
      (varD d ^ 2 - 2*varD d) * quad b d x ^ 1 + varD d ^ 2 := by ring
  simp_rw [he] at hh
  rw [avg_add,avg_add,avg_add,avg_mul,avg_mul,avg_const] at hh
  change 0 ≤ momentQ b d 3 + _ * momentQ b d 2 + _ * momentQ b d 1 + _ at hh
  rw [single_first,hd,centered_second b hd,centered_third b hd,m₂,m₃] at hh
  unfold varD at *
  unfold thirdD
  linarith only [hh]

def perpSpectrum (d : Ax → ℝ) (i : Ax) (u : ℝ) (k : Ax) :=
  d k - u/23 + if k=i then 24*u/23 else 0

theorem perpSpectrum_axis (hi : d i = -u) : perpSpectrum d i u i = 0 := by
  rw [perpSpectrum,hi,if_pos rfl]; ring

theorem perpSpectrum_trace (hd : ∑ i, d i = 0) (i : Ax) (u : ℝ) :
    ∑ k, perpSpectrum d i u k = 0 := by
  unfold perpSpectrum
  rw [sum_add_distrib,sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _),hd,
    sum_const,nsmul_eq_mul,card_univ,show Fintype.card Ax = 24 from Fintype.card_fin _]
  push_cast; ring

theorem perpSpectrum_quad (b : OB) (d : Ax → ℝ) (i : Ax) (u : ℝ) (x : Space) :
    quad b (perpSpectrum d i u) x = quad b d x - u/23*q x + 24*u/23 * ⟪x,b i⟫^2 := by
  rw [← quad_one b x]
  simp only [quad,perpSpectrum,add_mul,sub_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,
    sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _),mul_sum]

end
end Leech24.Rigidity
