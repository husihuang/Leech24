import Leech24.CountDefinitions
import Leech24.MomentFloor

/-!
# Positive combinations of the trace bound and spherical rows
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

def reward {R : Type*} [Field R] (l t : R) : Prices → R
  | [] => 0
  | (j,a,b)::ys => (a:R)/b * (if j=0 then t^2 - momentFloor l else Zonal.kernel j t)
      + reward l t ys

theorem raw_cast (t : ℚ) (n : ℕ) : ((Zonal.raw t n:ℚ):ℝ) = Zonal.raw (t:ℝ) n := by
  induction n using Nat.twoStepInduction
  · simp [Zonal.raw]
  · simp [Zonal.raw]
  · rename_i n h₀ h₁
    simp only [Zonal.raw]
    push_cast
    rw [h₀,h₁]

theorem reward_cast (l t : ℚ) (ys : Prices) :
    ((reward l t ys:ℚ):ℝ) = reward (l:ℝ) (t:ℝ) ys := by
  induction ys with
  | nil => simp [reward]
  | cons y ys ih =>
    rcases y with ⟨j,a,b⟩
    simp only [reward]
    split
    · unfold momentFloor scaledBias
      push_cast; rw [ih]
    · unfold Zonal.kernel
      push_cast
      rw [ih,raw_cast,raw_cast,Rat.cast_one]

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : Space →ₗ[ℝ] V} {l : ℝ}

theorem total_add (x : ι → Space) (p r : ℝ → ℝ) :
    total x (fun t => p t + r t) = total x p + total x r := by
  simp only [total,Finset.sum_add_distrib]

theorem total_scale (x : ι → Space) (p : ℝ → ℝ) (a : ℝ) :
    total x (fun t => a*p t) = a * total x p := by
  simp only [total,Finset.mul_sum]

theorem total_reward (h : LayerControl F) (hl : 0 < l) (hu : l < 9/5)
    (x : ι → Space) (hx : ∀ i, q (x i) = l) (hm : ∀ i, 2 ≤ q (F (x i))) (ys : Prices) :
    0 ≤ total (fun i => unitDir l (x i)) (fun t => reward l t ys) := by
  induction ys with
  | nil => simp [total,reward]
  | cons y ys ih =>
    rcases y with ⟨j,a,b⟩
    simp only [reward]
    rw [total_add,total_scale]
    refine add_nonneg (mul_nonneg (by positivity) ?_) ih
    by_cases hj : j=0
    · simp only [if_pos hj]
      exact h.units hl hu x hx hm
    · simp only [if_neg hj]
      exact Zonal.kernel_sum _ (fun i => unitDir l (x i))
        (fun i _ => by rw [unit_q l hl,hx,div_self hl.ne']) j

theorem capacity_of_total (x : ι → Space) (hx : ∀ i, q (x i) = 1) (p : ℝ → ℝ)
    (ht : 0 ≤ total x p) {b : ℕ} (hd : p 1 < b)
    (ho : ∀ i j, i ≠ j → p ⟪x i,x j⟫ ≤ -1) : Fintype.card ι ≤ b := by
  by_contra! hn
  have hp : (b:ℝ)+1 ≤ Fintype.card ι := by
    exact_mod_cast (show b+1 ≤ Fintype.card ι by omega)
  have he (i j : ι) : p ⟪x i,x j⟫ ≤ (if j=i then p 1+1 else 0)-1 := by
    split
    next hh =>
      rw [hh,show ⟪x i,x i⟫ = 1 from (real_inner_self_eq_norm_sq _).trans (hx i)]
      linarith
    next hh => simpa using ho i j (Ne.symm hh)
  have hs : total x p ≤ ∑ i : ι, ∑ j : ι, ((if j=i then p 1+1 else 0)-1) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),
    Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at hs
  have hv : (0:ℝ) < Fintype.card ι := by linarith
  nlinarith

end
end Leech24.Frame
