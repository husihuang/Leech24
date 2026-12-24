import Leech24.TernaryLifts
import Leech24.ResidueSigns

/-!
# Signed coordinate changes for the full lift count
-/
namespace Leech24.Ternary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Counting
variable {p s d : ℕ} {h k : ℤ} {a b r z : ZVec} {N : Submodule ℤ Space} {c : code N}

variable {σ : Finset Ax} {h' : ℤ}

def reverseSigns (σ : Finset Ax) (a : ZVec) : ZVec := fun i => Frame.turn σ i (a i)

theorem involutive (σ : Finset Ax) : Function.Involutive (reverseSigns σ) := by
  intro a
  funext i
  simp only [reverseSigns,Frame.turn]
  split_ifs <;> simp

theorem preserves (σ : Finset Ax) (a : ZVec) :
    Frame.energy (reverseSigns σ a) = Frame.energy a := by
  rw [energy_sum,energy_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [reverseSigns,Frame.turn]
  split <;> simp

theorem sum_change (σ : Finset Ax) (a : ZVec) :
    tot (reverseSigns σ a) = tot a - 2*∑ i ∈ σ, a i := by
  have ht : ∑ i ∈ σ, a i = ∑ i, if i ∈ σ then a i else 0 := by
    rw [← sum_filter];simp
  rw [tot_eq,tot_eq,ht,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [reverseSigns,Frame.turn]
  split <;> ring

theorem flip_iff (hr : ∀ i, 2*(p:ℤ) ∣ reverseSigns σ b i - r i)
    (hh : 2 ∣ h'-h-∑ i ∈ σ, b i) (s : ℕ) (a : ZVec) :
    reverseSigns σ a ∈ lifts p r h' s ↔ a ∈ lifts p b h s := by
  have he : (∀ i, 2*(p:ℤ) ∣ reverseSigns σ a i - r i) ↔
      ∀ i, 2*(p:ℤ) ∣ a i - b i := by
    apply forall_congr'
    intro i
    have hg : 2*(p:ℤ) ∣ reverseSigns σ a i - r i ↔
        2*(p:ℤ) ∣ reverseSigns σ a i - reverseSigns σ b i := by
      exact ⟨fun ha => by simpa only [sub_sub_sub_cancel_right] using dvd_sub ha (hr i),
        fun ha => by simpa only [sub_add_sub_cancel] using dvd_add ha (hr i)⟩
    rw [hg,reverseSigns,reverseSigns,Frame.turn,Frame.turn]
    split
    · rw [show -a i - -b i = -(a i-b i) by abel,dvd_neg]
    rfl
  simp only [lifts,Set.mem_setOf_eq,he,preserves,sum_change]
  refine and_congr_right fun hp => ?_
  have ht : 2 ∣ (∑ i ∈ σ, a i) - ∑ i ∈ σ, b i := by
    rw [← sum_sub_distrib]
    exact dvd_sum fun i _ => dvd_trans (dvd_mul_right _ _) (hp i)
  exact and_congr_left fun _ => by omega

theorem counts_turn (hr : ∀ i, 2*(p:ℤ) ∣ reverseSigns σ b i - r i)
    (hh : 2 ∣ h'-h-∑ i ∈ σ, b i) (s : ℕ) :
    (lifts p r h' s).ncard = (lifts p b h s).ncard := by
  have he : reverseSigns σ '' lifts p b h s = lifts p r h' s := by
    ext a
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (flip_iff hr hh _ _).mpr hu
    intro ha
    exact ⟨_,(flip_iff hr hh _ _).mp (by rwa [involutive σ]),involutive σ a⟩
  rw [← he,Set.ncard_image_of_injOn (involutive σ).injective.injOn]

end
end Leech24.Ternary
