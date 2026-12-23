import Leech24.ElevenDesign
import Leech24.GramBasis
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Averaging over the unit directions of the minimal shell
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}

def shell4 := sphere star_golay 4
def avg (f : Space → ℝ) := (∑ z ∈ shell4, f (unitPt z)) / 196560

theorem avg_add (f g : Space → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,Finset.sum_add_distrib,add_div]

theorem avg_sub (f g : Space → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg,Finset.sum_sub_distrib,sub_div]

theorem avg_mul (c : ℝ) (f : Space → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg,← Finset.mul_sum,mul_div_assoc]

theorem avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp only [avg,Finset.sum_const,nsmul_eq_mul,shell4,first_card]
  push_cast; ring

theorem avg_sum {ι : Type*} (s : Finset ι) (u : ι → Space → ℝ) :
    avg (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, avg (u i) := by
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]

theorem avg_congr (h : ∀ x, f x = g x) : avg f = avg g := congrArg avg (funext h)

theorem avg_nonneg (h : ∀ z ∈ shell4, 0 ≤ f (unitPt z)) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg h) (by norm_num)

def power (z : Space) (n : ℕ) := avg (fun x => ⟪x,z⟫^n)

theorem power_even (z : Space) (k : ℕ) (hk : k ≤ 5) :
    power z (2*k) = uniformMoment z (2*k) := by
  rw [power,avg,shell4,spherical_design star_golay z _ (by omega),first_card]
  push_cast; ring

theorem deriv_avg {h : ℝ → Space → ℝ} (hd : ∀ x, HasDerivAt (fun t => h t x) (g x) 0) :
    HasDerivAt (fun t => avg (h t)) (avg g) 0 := by
  simpa only [avg,Finset.sum_apply] using
    (HasDerivAt.sum (u := shell4) (fun i _ => hd (unitPt i))).div_const 196560

end
end Leech24.Rigidity
