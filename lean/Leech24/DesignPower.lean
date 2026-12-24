import Leech24.DesignMeasure

/-!
# The directional moments agree with actual surface integrals
-/
namespace Leech24.Design
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Shell Rigidity MeasureTheory
open scoped InnerProductSpace
variable {v w : Space} {f g : Space → ℝ} {n k : ℕ}

theorem integrate_mul (a : ℝ) (f : Space → ℝ) :
    integrate (fun x => a*f x) = a*integrate f := by
  unfold integrate
  rw [integral_const_mul]

theorem integrate_sum {ι : Type*} (s : Finset ι) (u : ι → Space → ℝ)
    (hc : ∀ i ∈ s, Continuous (u i)) :
    integrate (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, integrate (u i) :=
  integral_finset_sum s fun i hi => integrable (hc i hi)

theorem integrate_const (a : ℝ) : integrate (fun _ => a) = area*a := by
  rw [integrate,integral_const,smul_eq_mul]
  rfl

theorem integrate_congr (he : ∀ x, ‖x‖ = 1 → f x = g x) : integrate f = integrate g := by
  unfold integrate
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    he x.val (mem_sphere_zero_iff_norm.mp x.property))

theorem uniform_depends (he : q v = q w) (n : ℕ) : uniformMoment v n = uniformMoment w n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih _ => rw [uniformMoment,uniformMoment,ih,he]

theorem sum_direction (v : Space) (hk : k ≤ 11) :
    ∑ z ∈ shell4, ⟪unitPt z,v⟫^k = 196560 * uniformMoment v k := by
  rw [shell4,spherical_design _ _ k hk,first_card]
  norm_num

theorem surface_power (v : Space) (hk : k ≤ 11) :
    integrate (fun x => ⟪x,v⟫^k) = area * avg (fun x => ⟪x,v⟫^k) := by
  let T := fun z x : Space => ⟪x,‖v‖ • unitPt z⟫^k
  have hh (z : Space) (hz : z ∈ shell4) :
      integrate (T z) = integrate (fun x => ⟪x,v⟫^k) := by
    apply direction_integral
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    have ht : ‖unitPt z‖^2 = 1 := unit_q hz
    have hu : ‖unitPt z‖ = 1 := by nlinarith [norm_nonneg (unitPt z)]
    rw [hu,mul_one]
  have hc : ∀ z ∈ shell4, Continuous (T z) := by intro z _;unfold T;fun_prop
  have hs : integrate (fun x => ∑ z ∈ shell4, T z x) =
      integrate (fun _ => 196560 * uniformMoment v k) := by
    apply integrate_congr
    intro x hx
    have he : q (‖v‖ • x) = q v := by simp [q,norm_smul,hx]
    have ht (z : Space) : T z x = ⟪unitPt z,‖v‖ • x⟫^k := by
      unfold T
      rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm]
    simp only [ht,sum_direction _ hk,uniform_depends he k]
  rw [integrate_sum _ _ hc,integrate_const,Finset.sum_congr rfl hh,
    Finset.sum_const,show shell4.card = 196560 from first_card _,nsmul_eq_mul] at hs
  rw [avg,sum_direction v hk]
  push_cast at hs
  linarith only [hs]

end
end Leech24.Design
