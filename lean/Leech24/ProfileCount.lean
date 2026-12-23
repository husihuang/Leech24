import Leech24.BlockProfile
import Leech24.FlipLift
import Leech24.LayerUnion

/-!
# Comparing the restricted enumerator to the full capacity
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {N : Submodule ℤ Space} {p k : ℤ} {r l : ZVec} {σ : Finset Ax} {s : ℕ}

theorem full_profile (p : ℤ) (v : ZVec) :
    overSet p v Finset.univ =
    ⟨normNum v,tot v,flipProduct (steps p v) 1,flipProduct (steps p v) (-1)⟩ := by
  simp only [overSet,normNum_eq,tot_eq,flipProduct,steps,one_mul]
theorem profile_count (hp : Small p) (he : Oriented p r l σ)
    (hN : ExactGrid N) (hs : s ≤ cutoff p) (k : ℤ) (c : code N) :
    (overSet p (baseVec p k l c.val) Finset.univ).count p (bitH σ c) s ≤
      ((allowed p k r c s).card:ℤ) := by
  let b := baseVec p k l c.val
  let z := tot b - 2*(bitH σ c:ℤ)
  have hb (i : Ax) : |b i| ≤ p := (center_spec hp _).2
  have hz : 2 ∣ z := dvd_sub (base_even hp k l (hN.even_wt c.property)) (dvd_mul_right _ _)
  change (overSet p b Finset.univ).count p (bitH σ c) s ≤ _
  rw [full_profile]
  simp only [Profile.count]
  change (if 0 ≤ (s:ℤ)-normNum b ∧ ((s:ℤ)-normNum b) % (4*p) = 0 then
      readDigit (selectDigits (flipProduct (steps p b) 1) (flipProduct (steps p b) (-1)) z)
        (((s:ℤ)-normNum b)/(4*p)).toNat / 2 else 0) ≤ _
  split
  next hh =>
    let j := (((s:ℤ)-normNum b)/(4*p)).toNat
    have ht : (s:ℤ) = normNum b + 4*p*j := by
      have h₀ : 0 ≤ 4*p := by rcases hp with rfl|rfl <;> decide
      rw [show (j:ℤ) = ((s:ℤ)-normNum b)/(4*p) from
          Int.toNat_of_nonneg (Int.ediv_nonneg hh.1 h₀),
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hh.2)]
      ring
    rw [flip_count _ hz]
    have hm : (flips (steps p b) z j).card ≤ (allowed p k r c s).card := by
      refine Finset.card_le_card_of_injOn (switchVec p σ b) (fun t hmem => ?_)
        (switch_inj hp hb σ).injOn
      obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hmem
      have hd := (Finset.mem_filter.mp hu).2
      refine (allowed_mem hp hs).mpr ⟨switch_legal hp he k c t hv,?_⟩
      apply (Nat.cast_injective (R := ℤ))
      rw [energy_int,switch_norm hp hb,← Nat.cast_sum,hd]
      exact ht.symm
    change 2*((flips (steps p b) z j).card:ℤ)/2 ≤ _
    rw [Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0)]
    exact_mod_cast hm
  next => exact Int.natCast_nonneg _

end
end Leech24.Frame
