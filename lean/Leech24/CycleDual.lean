import Leech24.CycleGraph
import Leech24.StrictFarkas

/-!
# Separation and the normalized dual for the cycle programme
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

theorem lap_sum (f : Fin n → ℝ) : ∑ i, lap f i = 0 := by
  unfold lap
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,
    show (∑ i, f (i-1)) = ∑ i, f i from Equiv.sum_comp (Equiv.subRight 1) f,
    show (∑ i, f (i+1)) = ∑ i, f i from Equiv.sum_comp (Equiv.addRight 1) f]
  ring

theorem lap_adj (p w : Fin n → ℝ) : ∑ i, p i * lap w i = ∑ i, lap p i * w i := by
  have h1 : (∑ i, p i * w (i-1)) = ∑ i, p (i+1) * w i := by
    rw [← Equiv.sum_comp (Equiv.addRight 1) (fun i => p i * w (i-1))]
    simp
  have h2 : (∑ i, p i * w (i+1)) = ∑ i, p (i-1) * w i := by
    rw [← Equiv.sum_comp (Equiv.subRight 1) (fun i => p i * w (i+1))]
    simp
  simp only [lap,mul_sub,sub_mul,sum_sub_distrib,h1,h2,← mul_assoc,mul_comm _ (2:ℝ)]
  ring

def constraint (n : ℕ) [NeZero n] : (Fin n → ℝ) →ₗ[ℝ] (Option (Fin n) → ℝ) where
  toFun w j := j.elim (∑ i, w i) (lap w)
  map_add' u v := by
    ext j
    cases j <;> simp [lap,sum_add_distrib]
    ring
  map_smul' t u := by
    ext j
    cases j <;> simp [lap,mul_sum]
    ring

def rhs (d : Fin n → ℝ) (B : ℝ) (j : Option (Fin n)) :=
  j.elim ((n:ℝ)*B) d

def StrictSolution (d : Fin n → ℝ) (B : ℝ) :=
  ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, lap w i < d i) ∧ (∑ i, w i) < (n:ℝ)*B

theorem dual_obstruction (h : ¬ StrictSolution d B) :
    ∃ (a : ℝ) (p : Fin n → ℝ), 0 ≤ a ∧ (∀ i, 0 ≤ p i) ∧
      0 < a + ∑ i, p i ∧ (∀ i, 0 ≤ a + lap p i) ∧
      a*((n:ℝ)*B) + (∑ i, p i * d i) ≤ 0 := by
  have hd : rhs d B ∉ feasible (constraint n) := by
    rintro ⟨w,hw,hh⟩
    exact h ⟨w,hw,fun i => hh (some i),hh none⟩
  obtain ⟨q,hq,hb,hp,hn⟩ := strict_farkas hd
  rw [Fintype.sum_option] at hb hp
  refine ⟨q none,fun i => q (some i),hq none,fun i => hq _,hp,?_,hb⟩
  intro i
  have he := hn (Pi.single i 1) (fun j => by simp [Pi.single_apply]; split <;> simp)
  rw [Fintype.sum_option] at he
  change 0 ≤ q none * (∑ j, (Pi.single i 1 : Fin n → ℝ) j) +
    ∑ j, q (some j)*lap (Pi.single i 1) j at he
  rw [lap_adj (fun j => q (some j))] at he
  simpa [Pi.single_apply] using he

end
end Leech24.Cycles
