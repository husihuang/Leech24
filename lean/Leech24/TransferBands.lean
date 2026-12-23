import Leech24.Bands

/-!
# The jump rules of the six transfer coordinates
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d x t : ℝ} {s : Bool}

namespace Transfer
variable {c : Transfer}

def eval (c : Transfer) (g : ℚ) (s : Bool) (d : ℝ) :=
  if g = 0 then 0 else if s then c.coeff.short (d/g) else
    if d < 5*(g:ℝ) then c.coeff.long (2-d/g) else 0

def check (g a b : ℚ) := clean a b (2*g) && clean a b (4*g) && clean a b (5*g)

def left (c : Transfer) (g a : ℚ) : Aff :=
  if a < 2*g then ⟨c.c₄+2*c.c₅,-c.c₅/g⟩ else
    (if a < 5*g then (⟨-120*c.c₃,24*c.c₃/g⟩:Aff) else ⟨0,0⟩).add
      ⟨if a < 4*g then -4048*c.c₆ else 0,0⟩

def right (c : Transfer) (g a : ℚ) : Aff :=
  if a < 5*g then
    (if a < 2*g then (⟨c.c₁+2*c.c₂,-c.c₂/g⟩:Aff) else ⟨0,0⟩).add
      ⟨5*c.c₃,-c.c₃/g⟩
  else ⟨0,0⟩

def piece (c : Transfer) (g a : ℚ) (s : Bool) : Aff :=
  if g = 0 then ⟨0,0⟩ else if s then c.left g a else c.right g a

theorem switches (hg : 0 < g) (h : InBand g a b d) (hc : check g a b = true) :
    (d/(g:ℝ) < 2 ↔ a < 2*g) ∧ (d/(g:ℝ) < 4 ↔ a < 4*g) ∧
    (d/(g:ℝ) < 5 ↔ a < 5*g) ∧ (d < 5*(g:ℝ) ↔ a < 5*g) := by
  simp only [check,Bool.and_eq_true] at hc
  have hp : 0 < (g:ℝ) := by exact_mod_cast hg
  simp only [div_lt_iff₀ hp]
  have h₅ : d < 5*(g:ℝ) ↔ a < 5*g := by simpa using h.branch le_rfl hc.2
  exact ⟨by simpa using h.branch (by linarith : 2*g ≤ 5*g) hc.1.1,
    by simpa using h.branch (by linarith : 4*g ≤ 5*g) hc.1.2,h₅,h₅⟩

end Transfer
end
end Leech24.Radial
