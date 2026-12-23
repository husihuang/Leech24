import Leech24.BlockRadix

/-!
# Orientation of the residue classes and the induced change in height
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

def other (p b : ℤ) := if b ≤ 0 then b+2*p else b-2*p

def turn (s : Finset Ax) (i : Ax) (v : ℤ) := if i ∈ s then -v else v

variable {N : Submodule ℤ Space} {p k : ℤ} {r l : ZVec} {σ : Finset Ax}

def Oriented (p : ℤ) (r l : ZVec) (σ : Finset Ax) :=
  ∀ i, p ∣ r i - turn σ i (l i)

def corrHeight (σ : Finset Ax) (c : code N) :=
  height c + ∑ i ∈ σ, bits c.val i

def bitH (σ : Finset Ax) (c : code N) := (corrHeight σ c % 2).toNat

theorem bitH_cases (σ : Finset Ax) (c : code N) : bitH σ c = 0 ∨ bitH σ c = 1 := by
  unfold bitH
  omega

theorem bitH_mod (σ : Finset Ax) (c : code N) : 2 ∣ (bitH σ c:ℤ) - corrHeight σ c := by
  unfold bitH
  omega

def baseVec (p k : ℤ) (l : ZVec) (c : Word) : ZVec :=
  fun i => center p (residue p k l c i)

theorem center_spec (hp : Small p) (a : ℤ) :
    2*p ∣ center p a - a ∧ |center p a| ≤ p := by
  rw [abs_le,center]
  rcases hp with rfl|rfl <;> constructor <;> omega

theorem center_parity (hp : Small p) (k l b : ℤ) :
    2 ∣ center p (2*k*l+p*b)-b := by
  have h := (center_spec hp (2*k*l+p*b)).1
  obtain ⟨t,ht⟩ := hp.odd
  obtain ⟨w,hw⟩ := h
  exact ⟨p*w+k*l+t*b,by linear_combination hw + b*ht⟩

theorem base_even (hp : Small p) (k : ℤ) (l : ZVec) {c : Word} (hc : 2 ∣ wt c) :
    2 ∣ tot (baseVec p k l c) := by
  have h : 2 ∣ tot (baseVec p k l c) - wt c := by
    rw [wt,tot_eq,tot_eq,← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => center_parity hp k (l i) (bits c i)
  omega

theorem other_spec (hp : Small p) {b : ℤ} (hb : |b| ≤ p) :
    other p b ≠ b ∧ 2*p ∣ other p b-b ∧ 4 ∣ other p b-b-2 ∧
    other p b ^ 2 = b^2 + 4*p*(increase p b:ℤ) := by
  have ht : (increase p b:ℤ) = p-|b| := Int.toNat_of_nonneg (by omega)
  rw [ht,other]
  split
  next h =>
    rw [abs_of_nonpos h]
    rcases hp with rfl|rfl <;> exact ⟨by omega,by omega,by omega,by ring⟩
  next h =>
    rw [abs_of_nonneg (by omega)]
    rcases hp with rfl|rfl <;> exact ⟨by omega,by omega,by omega,by ring⟩

theorem oriented_residue (h : Oriented p r l σ) (hp : Small p) (k : ℤ)
    (c : Word) (i : Ax) {a : ℤ} (ha : 2*p ∣ a - baseVec p k l c i) :
    2*p ∣ turn σ i a - residue p k r c i := by
  have hx := (center_spec hp (residue p k l c i)).1
  change 2*p ∣ a - center p (residue p k l c i) at ha
  have hz : 2*p ∣ a-residue p k l c i := by
    simpa only [sub_add_sub_cancel] using dvd_add ha hx
  obtain ⟨b,hb⟩ := h i
  obtain ⟨d,hd⟩ := hz
  rw [residue] at hd ⊢
  unfold turn at hb ⊢
  by_cases hi : i ∈ σ
  · rw [if_pos hi] at hb ⊢
    exact ⟨-d-k*b-bits c i,by linear_combination -hd-2*k*hb⟩
  · rw [if_neg hi] at hb ⊢
    exact ⟨d-k*b,by linear_combination hd-2*k*hb⟩

end
end Leech24.Frame
