import Leech24.TransferBands

/-!
# Affine interpolation with strict and weak transfer cutoffs
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d x t : ℝ} {s : Bool}

namespace Transfer
variable {c : Transfer}

theorem left_ok (c : Transfer) (hg : 0 < g) (h : InBand g a b d) (hc : check g a b = true) :
    (c.left g a).val d = c.coeff.short (d/g) := by
  obtain ⟨h₂,h₄,h₅,_⟩ := switches hg h hc
  rw [left,Switch.Coeff.short,if_congr h₂ rfl rfl]
  by_cases ha : a < 2*g
  · simp [ha,Aff.val,coeff]
    ring
  rw [if_neg ha,if_neg ha,Aff.val_add,if_congr h₄ rfl rfl]
  have he : (if a < 5*g then (⟨-120*c.c₃,24*c.c₃/g⟩:Aff) else ⟨0,0⟩).val d =
      -24*c.coeff.c₃*max 0 (5-d/(g:ℝ)) := by
    by_cases hk : a < 5*g
    · rw [if_pos hk,max_eq_right (sub_nonneg.mpr (h₅.mpr hk).le)]
      simp [Aff.val,coeff]
      ring
    rw [if_neg hk,max_eq_left (sub_nonpos.mpr (not_lt.mp (mt h₅.mp hk)))]
    simp
  rw [he]
  by_cases hk : a < 4*g <;> simp [hk,Aff.val,coeff]
  ring

theorem right_ok (c : Transfer) (hg : 0 < g) (h : InBand g a b d) (hc : check g a b = true) :
    (c.right g a).val d =
    if d < 5*(g:ℝ) then c.coeff.long (2-d/g) else 0 := by
  obtain ⟨h₂,_,_,h₅⟩ := switches hg h hc
  rw [right,if_congr h₅ rfl rfl]
  by_cases ha : a < 5*g
  · rw [if_pos ha,if_pos ha,Switch.Coeff.long,Aff.val_add]
    by_cases hx : a < 2*g
    · have hp := sub_pos.mpr (h₂.mpr hx)
      rw [if_pos hx,if_pos hp,max_eq_right hp.le]
      simp [Aff.val,coeff]
      ring
    have hn := sub_nonpos.mpr (not_lt.mp (mt h₂.mp hx))
    rw [if_neg hx,if_neg (not_lt.mpr hn),max_eq_left hn]
    simp [Aff.val,coeff]
    ring
  simp [ha]

theorem piece_ok (c : Transfer) (hg : 0 ≤ g) (h : InBand g a b d) (hc : check g a b = true)
    (s : Bool) : (c.piece g a s).val d = c.eval g s d := by
  rcases hg.eq_or_lt with he|hp
  · simp [piece,eval,← he]
  cases s <;> simp only [piece,eval,if_neg hp.ne',Bool.false_eq_true,if_false,if_true]
  · exact c.right_ok hp h hc
  · exact c.left_ok hp h hc

end Transfer
end
end Leech24.Radial
