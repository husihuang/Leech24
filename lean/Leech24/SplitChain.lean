import Leech24.BandChain

/-!
# Breaking large interval tests into individual kernel calls
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d x t : ℝ} {s : Bool}

variable {v : ℚ} {f : Band → Bool} {l u : List ℚ}

/-- For large polynomials the checks can be performed in separate kernel calls. -/
theorem cons_chain (h : f ⟨s,a,b⟩ = true) (ht : chain f s v b l = true) :
    chain f s v a (b::l) = true := by
  rw [chain,h,ht]; rfl

theorem chain_nil (h : v ≤ a) : chain f s v a [] = true := by
  rw [chain,decide_eq_true_eq]; exact h

theorem full_intro (hg : 5*g < v) (h : chain f s v g l = true) :
    fullChain f s v g l = true := by
  rw [fullChain,decide_eq_true hg,h]; rfl

end
end Leech24.Radial
