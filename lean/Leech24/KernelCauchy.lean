import Leech24.Gegenbauer

/-!
# The square of a zonal sum is bounded by its harmonic energy
-/
namespace Leech24.Zonal
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame MvPolynomial

theorem kernel_cauchy {ι : Type*} (s : Finset ι) (x : ι → Space)
    (hx : ∀ i ∈ s, q (x i) = 1) (n : ℕ) (a : ι → ℝ) {u : Space} (hu : q u = 1) :
    (∑ i ∈ s, a i * kernel n ⟪x i,u⟫)^2 ≤
      ∑ i ∈ s, ∑ j ∈ s, a i*a j*kernel n ⟪x i,x j⟫ := by
  let r := ∑ i ∈ s, a i * kernel n ⟪x i,u⟫
  let t := s.image (@some ι)
  let y : Option ι → Space := fun o => o.elim u x
  let b : Option ι → ℝ := fun o => o.elim (-r) a
  have hnone : none ∉ t := by simp [t]
  have hi : Set.InjOn (@some ι) (↑s) := fun _ _ _ _ h => Option.some.inj h
  have hp (i : Option ι) (h : i ∈ insert none t) : q (y i) = 1 := by
    rcases Finset.mem_insert.mp h with rfl|h'
    · exact hu
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h'
    exact hx k hk
  have he := kernel_positive _ y hp n b
  have hs (f : Option ι → ℝ) :
      ∑ i ∈ insert none t, f i = f none + ∑ i ∈ s, f (some i) := by
    rw [Finset.sum_insert hnone,Finset.sum_image hi]
  simp only [hs,y,b,Option.elim_none,Option.elim_some,Finset.sum_add_distrib] at he
  have h₁ : (∑ i ∈ s, -r*a i*kernel n ⟪u,x i⟫) = -r*r := by
    change _ = -r * ∑ i ∈ s, a i * kernel n ⟪x i,u⟫
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (x i) u,mul_assoc]
  have h₂ : (∑ i ∈ s, a i*(-r)*kernel n ⟪x i,u⟫) = -r*r := by
    change _ = -r * ∑ i ∈ s, a i * kernel n ⟪x i,u⟫
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [real_inner_self_eq_norm_sq,← q,hu,kernel_one,h₁,h₂] at he
  change r^2 ≤ _
  linarith

theorem kernel_vanish {ι : Type*} (s : Finset ι) (x : ι → Space)
    (hx : ∀ i ∈ s, q (x i) = 1) (n : ℕ)
    (he : (∑ i ∈ s, ∑ j ∈ s, kernel n ⟪x i,x j⟫) = 0)
    {u : Space} (hu : q u = 1) : (∑ i ∈ s, kernel n ⟪x i,u⟫) = 0 := by
  have hh := kernel_cauchy s x hx n (fun _ => 1) hu
  simp only [one_mul,he] at hh
  exact sq_eq_zero_iff.mp (hh.antisymm (sq_nonneg _))

end
end Leech24.Zonal
