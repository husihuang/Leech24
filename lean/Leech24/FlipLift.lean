import Leech24.ResidueSigns
import Leech24.FlipDigits

/-!
# Every counted subset supplies a different admissible lift
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def switchVec (p : ℤ) (σ : Finset Ax) (b : ZVec) (t : Finset Ax) : ZVec :=
  fun i => turn σ i (if i ∈ t then other p (b i) else b i)

def steps (p : ℤ) (b : ZVec) (i : Ax) := increase p (b i)

variable {N : Submodule ℤ Space} {p k : ℤ} {r l b : ZVec} {σ : Finset Ax} {t : Finset Ax}

theorem switch_inj (hp : Small p) (hb : ∀ i, |b i| ≤ p) (σ : Finset Ax) :
    Function.Injective (switchVec p σ b) := by
  intro s t he
  ext i
  have hx := (other_spec hp (hb i)).1
  have ha := congrFun he i
  by_cases hi : i ∈ σ <;> by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [switchVec,turn,hi,hs,ht,hx,Ne.symm hx] at ha ⊢

theorem switch_norm (hp : Small p) (hb : ∀ i, |b i| ≤ p) (σ t : Finset Ax) :
    normNum (switchVec p σ b t) = normNum b + 4*p*∑ i ∈ t, (steps p b i:ℤ) := by
  have he : ∑ i ∈ t, (steps p b i:ℤ) =
      ∑ i, if i ∈ t then (steps p b i:ℤ) else 0 := by rw [← Finset.sum_filter]; simp
  rw [normNum_eq,normNum_eq,he,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := (other_spec hp (hb i)).2.2.2
  by_cases hs : i ∈ σ <;> by_cases ht : i ∈ t <;> simp [switchVec,turn,hs,ht,steps,hh]

theorem switch_sum (hp : Small p) (k : ℤ) (l : ZVec) (σ t : Finset Ax) (c : Word) :
    let v := baseVec p k l c
    4 ∣ tot (switchVec p σ v t) - tot v - 2*(t.card:ℤ) +
      2*(∑ i ∈ σ, bits c i) := by
  intro v
  have h₁ : (t.card:ℤ) = ∑ i : Ax, if i ∈ t then (1:ℤ) else 0 := by
    simp
  have h₂ : ∑ i ∈ σ, bits c i = ∑ i, if i ∈ σ then bits c i else 0 := by
    rw [← Finset.sum_filter]; simp
  rw [tot_eq,tot_eq,h₁,h₂,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have hi : |v i| ≤ p := (center_spec hp _).2
  have hx := (other_spec hp hi).2.2.1
  have ho : 2 ∣ v i - bits c i := center_parity hp k (l i) (bits c i)
  by_cases hs : i ∈ σ <;> by_cases ht : i ∈ t <;>
    simp only [switchVec,turn,hs,ht,if_true,if_false] <;> omega

theorem switch_legal (hp : Small p) (hr : Oriented p r l σ) (k : ℤ)
    (c : code N) (t : Finset Ax)
    (he : 4 ∣ tot (baseVec p k l c.val)-2*(bitH σ c:ℤ)+2*(t.card:ℤ)) :
    Legal p k r c (switchVec p σ (baseVec p k l c.val) t) := by
  constructor
  · intro i
    refine oriented_residue hr hp k c.val i ?_
    split
    · exact (other_spec hp (center_spec hp _).2).2.1
    · simp
  · have hh := bitH_mod σ c
    unfold corrHeight at hh
    have hs := switch_sum hp k l σ t c.val
    dsimp only at hs
    omega

end
end Leech24.Frame
