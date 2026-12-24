import Leech24.OriginalChecks
import Leech24.ShorteningBound

/-!
# Unconditional and fixed-size column bounds from Tables B1 and B3
-/
namespace Leech24.Shortened
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset
variable {m t : ℕ} {S : Scheme} {z : Record}

variable {old : Bool}

/-- At arbitrary mass X this is the residual inequality with the full
offset. Its last term disappears at the required size or in a row
without a balance adjustment. -/
theorem residual (hc : checkRow old m t)
    (D : Mixture (problem m t) (originalRow old m t).cert.rows) :
    let z := originalRow old m t
    (D.total-1)*(z.cert.r:ℝ) ≤ (z.cert.b:ℝ)+z.offset*((required m t:ℝ)-D.total) := by
  let z := originalRow old m t
  obtain ⟨_,_,_,_,hr,_,hb,_,ht⟩ := hc
  have hh := D.bound ht
  have he : 0 ≤ rate z := hr
  have hi : ((rate z).toNat:ℝ) = (z.cert.r:ℝ)+z.offset := by
    have hq : ((rate z).toNat:ℤ) = (z.cert.r:ℤ)+z.offset := Int.toNat_of_nonneg he
    exact_mod_cast hq
  change (D.total-1)*((rate z).toNat:ℝ) ≤ _ at hh
  rw [hi] at hh
  have hn : ((rightSide (problem m t) z.cert):ℝ) ≤
      (z.cert.b:ℝ) + z.offset*((required m t:ℝ)-1) := by exact_mod_cast hb
  rw [rightSide,Int.cast_sub] at hn
  change (D.total-1)*(z.cert.r:ℝ) ≤ (z.cert.b:ℝ)+z.offset*((required m t:ℝ)-D.total)
  linarith only [hh.trans hn]

theorem original_bound (hc : checkRow old m t)
    (D : Mixture (problem m t) (originalRow old m t).cert.rows)
    (h : t = 0 ∨ D.total = (required m t:ℝ)) :
    D.total ≤ ((originalRow old m t).cert.upper:ℝ) := by
  let z := originalRow old m t
  have hres := residual hc D
  obtain ⟨hr,hb,hc',_,_,hz,_,_,_⟩ := hc
  have hh : (D.total-1)*(z.cert.r:ℝ) ≤ (z.cert.b:ℝ) := by
    apply hres.trans
    rcases h with h|h
    · rw [hz h,Int.cast_zero,zero_mul,add_zero]
    rw [h,sub_self,mul_zero,add_zero]
  unfold Rounded at hc'
  rw [if_neg (not_lt.mpr hb)] at hc'
  have hp : (0:ℝ) < z.cert.r := by exact_mod_cast hr
  have hm : (z.cert.b:ℝ) ≤ ((z.cert.upper:ℝ)-1)*z.cert.r := by exact_mod_cast hc'.2.2
  exact (sub_le_sub_iff_right (1:ℝ)).mp (le_of_mul_le_mul_right (hh.trans hm) hp)

theorem table_B1 (h₁ : 11 ≤ m) (h₂ : m ≤ 17) :
    let z := originalRow true m 0
    Rounded z.cert ∧ z.cert.upper < 1024 ∧
    ∀ D : Mixture (problem m 0) z.cert.rows, D.total ≤ (z.cert.upper:ℝ) := by
  have hc := checked1 h₁ h₂
  exact ⟨hc.2.2.1,hc.2.2.2.1,fun D => original_bound hc D (Or.inl rfl)⟩

theorem table_B3 (h : Listed m t) :
    let z := originalRow false m t
    Rounded z.cert ∧ z.cert.upper < required m t ∧
    ∀ D : Mixture (problem m t) z.cert.rows,
      (t = 0 ∨ D.total = (required m t:ℝ)) → D.total ≤ (z.cert.upper:ℝ) := by
  have hc := checked8 h
  exact ⟨hc.2.2.1,hc.2.2.2.1,original_bound hc⟩

end
end Leech24.Shortened
