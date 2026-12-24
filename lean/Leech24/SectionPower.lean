import Leech24.SectionMeasure

/-!
# Equal directional moments give the surface moments
-/
namespace Leech24.Sections
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open MeasureTheory
open scoped InnerProductSpace
variable {v w : E} {f g : E → ℝ} {n k t : ℕ} {S : Finset E}

theorem integrate_mul (a : ℝ) (f : E → ℝ) :
    integrate (fun x => a*f x) = a*integrate f := by
  unfold integrate
  rw [integral_const_mul]

theorem integrate_sum {ι : Type*} (s : Finset ι) (u : ι → E → ℝ)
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


open Finset

def Uniform (S : Finset E) (t : ℕ) : Prop :=
  ∀ k ≤ t, ∀ v w : E, ‖v‖ = ‖w‖ →
    (∑ z ∈ S, ⟪z,v⟫^k) = ∑ z ∈ S, ⟪z,w⟫^k

def balance (S : Finset E) (f : E → ℝ) :=
  (S.card:ℝ) * integrate f - area * ∑ z ∈ S, f z

theorem surface_power (hu : ∀ z ∈ S, ‖z‖ = 1) (hs : Uniform S t)
    (v : E) (hk : k ≤ t) : balance S (fun x => ⟪x,v⟫^k) = 0 := by
  let T := fun z x : E => ⟪x,‖v‖ • z⟫^k
  have hh (z : E) (hz : z ∈ S) :
      integrate (T z) = integrate (fun x => ⟪x,v⟫^k) := by
    apply direction_integral
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),hu _ hz,mul_one]
  have hc : ∀ z ∈ S, Continuous (T z) := by intro z _;unfold T;fun_prop
  have he : integrate (fun x => ∑ z ∈ S, T z x) =
      integrate (fun _ => ∑ z ∈ S, ⟪z,v⟫^k) := by
    apply integrate_congr
    intro x hx
    have ht (z : E) : T z x = ⟪z,‖v‖ • x⟫^k := by
      unfold T
      rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm]
    simp only [ht]
    exact hs _ hk _ _ (by simp [norm_smul,hx])
  rw [integrate_sum _ _ hc,integrate_const,Finset.sum_congr rfl hh,
    Finset.sum_const,nsmul_eq_mul] at he
  exact sub_eq_zero.mpr he

theorem balance_mul (S : Finset E) (a : ℝ) (f : E → ℝ) :
    balance S (fun x => a*f x) = a*balance S f := by
  rw [balance,integrate_mul,← mul_sum,balance]
  ring

theorem balance_sum {ι : Type*} (S : Finset E) (s : Finset ι) (u : ι → E → ℝ)
    (hc : ∀ i ∈ s, Continuous (u i)) :
    balance S (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, balance S (u i) := by
  unfold balance
  rw [integrate_sum _ _ hc,Finset.sum_comm (s := S)]
  simp only [mul_sum,sum_sub_distrib]

end
end Leech24.Sections
